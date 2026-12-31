"""Audit the finite catalogue bounds. Default checks both supplied result
tables and regenerates the application and size-five exclusion. --deep
also regenerates representatives and compiles and runs two C++14 provers.
"""
from pathlib import Path
from itertools import combinations
from math import comb
from collections import defaultdict,Counter
import hashlib,json,os,sys,time,tempfile,subprocess,argparse,shutil,platform
import layers as L
import library as F
import plans as P
from library import HERE,E,UP,encode,need
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    z=UP/'checks.json'
    need(sha(z)=='7cd0c9b353debe22669669887c877f47da5b56c8d986168aa68bc4ce90775d4c')
    files=json.loads(z.read_bytes())['sources']
    code={p.name:sha(p)for p in sorted(HERE.iterdir())if p.suffix in {'.py','.cpp','.lean'}}
    return dict(upstream=sha(z),quotes=sha(UP/'quotes.json'),code=code,
          evidence={p.name:sha(p)for p in sorted(E.iterdir())if p.is_file()and p!=LOCK})

def outputs():
    roots={};counts=Counter();sizes=Counter()
    b3=tuple(L.boxes(3))
    need(len(b3)==216)
    a=L.small()
    need(sum(v for k,v in enumerate(a)if k.bit_count()==7)==96)
    for z in (E/'representatives.txt').read_text('ascii').splitlines():
        s,n=z.split();t=int(s,16);w=t.bit_count()
        need(w in (15,16,17)and t not in roots and all(t&b for b in b3))
        roots[t]=int(n)
        need(L.canon3(t)==(t,int(n)))
        counts[w]+=1;sizes[w]+=int(n)
    need(counts=={15:1,16:14,17:309}and sizes=={15:6912,16:432000,17:19865088})
    # Derive the exact case lists, including intersections A and B.
    color=set()
    for ab,c in [(15,10),(16,9),(17,9)]:
        for t in roots:
            if ab<t.bit_count():continue
            for p in combinations(L.bits(t),ab-t.bit_count()):color.add((ab,c,t,L.indices(p)))
    sizes_4=[(5,10,10),(6,9,10),(7,8,10),(7,9,9),(8,8,9),(8,9,9)]
    second={(a,b,c,t)for a,b,c in sizes_4 for t in roots if t.bit_count()<=a+b}
    expect=[668,357]
    need([len(color),len(second)]==expect)
    # Cross-check every root's triple and completion counts, not just totals.
    audits=[];gcounts={};orbits={}
    for k,name in enumerate(['colors','overlap']):
        rows=[];wins=[];tally=Counter();matches=Counter();hits={}
        for z in (E/(name+'.txt')).read_text('ascii').splitlines():
            r=z.split();typ=r[0]
            if typ=='G':need(k==1);gcounts[int(r[1])]=int(r[2]);continue
            if typ=='O':need(k==1);orbits[int(r[1])]=list(map(int,r[2:]));continue
            if typ=='W':
                u=tuple(int(v,16)for v in r[1:])
                need(len(u)==4 and all(all(b&(a|c) for b in b3)for a,c in combinations(u,2)))
                need([v.bit_count()for v in u]==[6,9,10,10])
                wins.append(u);continue
            p,q,x,y=map(int,r[-4:])
            if name=='colors':
                need(typ=='R'and len(r)==10)
                ab,c,t,h=int(r[1]),int(r[2]),int(r[3],16),int(r[4],16)
                color.remove((ab,c,t,h))
                need(int(r[5])==sum(1 for b in b3 if not b&h and (b&t).bit_count()==1))
                need(p>=q and (p>0))
            else:
                need(typ=='S'and len(r)==9)
                a,b,c=map(int,r[1:4]);t=int(r[4],16);ab=a+b
                second.remove((a,b,c,t));need(p<=q)
            rows.append((p,q,x,y))
            hits[ab,c,t]=tuple(l+v for l,v in zip(hits.get((ab,c,t),(0,0)),(x,y)))
            tally[ab]+=x;matches[ab]+=y
        totals=list(map(sum,zip(*rows)))
        need(len(rows)==expect[k]and totals[2:]==[21,1]and len(wins)==1)
        need([tally[a]for a in (15,16,17)]==[2,0,19])
        need([matches[a]for a in (15,16,17)]==[1,0,0])
        audits.append((hits,wins,totals))
    need(not color and not second)
    need(audits[0][:2]==audits[1][:2])
    need(gcounts==sizes and orbits=={i:[counts[i],sizes[i]]for i in counts})
    w=audits[0][1][0]
    return dict(roots=orbits,totals=[a[2]for a in audits],rows=expect,witness=w)

def deep():
    got,profiles=L.roots(17,True)
    r=''.join(f'{t:016x} {n}\n'for t,n in got.items()).encode('ascii')
    need(r==(E/'representatives.txt').read_bytes())
    cxx=os.environ.get('CXX','g++')
    with tempfile.TemporaryDirectory()as tmp:
        for k in ('colors','overlap'):
            exe=Path(tmp)/(k+('.exe'if os.name=='nt'else''))
            flags=['-std=c++14','-O3','-Wall','-Wextra','-fmax-errors=1']
            if os.name=='nt':flags.append('-static')
            if platform.machine().lower()in ('x86_64','amd64'):flags.append('-march=native')
            print('rebuilding',k,flush=True)
            a=subprocess.run([cxx,*flags,str(HERE/(k+'.cpp')),'-o',str(exe)],
                             capture_output=True,timeout=180)
            need(not a.returncode and not a.stderr,a.stderr[-800:])
            a=subprocess.run([str(exe)],input=r,capture_output=True,timeout=7200)
            need(not a.returncode and not a.stderr,a.stderr[-800:])
            need(a.stdout.replace(b'\r\n',b'\n')==(E/(k+'.txt')).read_bytes(),k)
            print('identical',k,len(a.stdout.splitlines()),flush=True)

def run(args):
    need(__debug__)
    start=time.perf_counter()
    need(not args.write or args.deep,'new locks require both independent enumeration runs')
    expected=None if args.write else json.loads(LOCK.read_bytes())
    got={}
    def check(k,s):
        got[k]=json.loads(encode(s))
        if expected is not None:need(got[k]==expected[k],k)
        print('PASS',k,round(time.perf_counter()-start,2),'seconds elapsed',flush=True)
    check('sources',sources())
    need(encode(F.run())==(E/'library.json').read_bytes())
    check('audits',outputs())
    v=P.analyse(got['audits']['witness'])
    need(encode(v)==(E/'plans.json').read_bytes())
    check('family',dict(labelled=v['labelled4'],no71=v['five']['tried'],
             tradeoffs=[[a[x]for x in ('peak','total','designs')]for a in v['frontier']]))
    if args.deep:deep()
    if args.write:
        need(got['sources']==sources())
        LOCK.write_bytes(encode(got))
    else:need(got==expected)
    print('checks.json',sha(LOCK),round(time.perf_counter()-start,2),'seconds elapsed')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--deep',action='store_true')
    p.add_argument('--write',action='store_true')
    run(p.parse_args())
