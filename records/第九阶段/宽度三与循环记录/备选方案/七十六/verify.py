"""76-card exclusion, expansion to 85, equality types, and prices.
Default rechecks every returned minimal table, but reuses the completed
search logs. --deep also regenerates those logs (hours).
"""
from survey import *
import scores,batch,upper,reverse,re,json
from collections import Counter
from pairings import cross
from itertools import combinations,combinations_with_replacement
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    parent=F/'evidence'/'checks.json'
    need(sha(parent)=='0cb2eaf85c44d3eb874386a2cb607315313b04f1a073dc15baa3763f55c22e9a')
    files=[p for p in H.iterdir()if p.suffix in {'.py','.cpp','.hpp','.lean'}]
    files+=[p for p in E.iterdir()if p.is_file()and p!=LOCK]
    files+=[parent]+[F/(n+'.py')for n in ('pairings','orbit','enumerate36')]+[F/'pairs.cpp']
    files+=[K/(n+'.py')for n in ('plans','library','layers')]
    files+=[F/'evidence'/(n+'.txt')for n in ('cores','covers','roots')]
    return {Path(os.path.relpath(f,H)).as_posix():sha(f)for f in files}
def read(name):return (E/name).read_bytes()
def agree(name,b,write):
    if write:(E/name).write_bytes(b)
    need(read(name)==b,name)
def formal(name,n,base=H):
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default)if default.exists()else'lean'))
    raw=(base/name).read_text('utf8')
    need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',raw))
    a=subprocess.run([cmd,name],cwd=base,capture_output=True,encoding='utf8',timeout=300)
    need(a.returncode==0 and not a.stderr,a.stdout[-500:],a.stderr[-300:])
    v=[]
    for line in a.stdout.splitlines():
        g=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        need(g,line)
        dep=g[2].split(', ')if g[2]else[]
        need(set(dep)<={'propext','Quot.sound','Classical.choice'})
        v.append([g[1],dep])
    need(len(v)==raw.count('#print axioms')==n)
    return v
def pairs():
    masks=scores.rooted()
    need(len(masks)==267)
    a,b=read('dual57.txt'),lzma.decompress(read('extra57.txt.xz'))
    inv=reverse.check(a,b)
    need(inv[1:]==[292358,0,0])
    ids=((i,j)for j in range(267)for i in range(j+1))
    hist=Counter();calls=0
    for (i,j),line in zip(ids,read('pairs57.txt').splitlines(),strict=True):
        s,u,v,n,x,y,*tail=map(int,line.split())
        need((s,u,v)==(57,i,j)and x>=n==sum(tail)and y==0 and min(tail)>=0)
        low=masks[i].bit_count()+masks[j].bit_count()-57
        need(len(tail)==23-low)
        for h,count in enumerate(tail):hist[h]+=count
        calls+=x
    need(calls==30429066 and sum(hist.values())==29285018)
    cases=[]
    for t in combinations_with_replacement(range(0,39),4):
        a,b,c,d=t
        if sum(t)!=76 or a+b<35:continue
        need(a+b+c<=57)
        if a+c>=38:cases.append(t)
    need(cases==[(18,18,20,20),(19,19,19,19)])
    return dict(shapes=cases,fill_nodes=calls,extra=hist,inverse=inv)
def catalog(tmp,quick,write):
    # Verify every W against its S bucket and check that the assigned
    # root triples form exactly the complete set of work items.
    exe=None if quick else compile_cpp('normalize',tmp)
    v,stats=batch.library(exe)
    if quick:
        records=read('minimal38.txt')
        v={int(a,16):int(b)for a,b in(z.split()for z in records.splitlines())}
        stats.update(classes=len(v),labeled=sum(v.values()))
    agree('minimal38.txt',''.join(f'{m:064x} {v[m]}\n'for m in sorted(v)).encode(),write)
    need(all(0<m<1<<256 and m.bit_count()==38 and 7962624%j==0 for m,j in v.items()))
    for m in sorted(v)[::73 if quick else 13]:
        need(O.canonical(m)==(m,v[m])and O.minimal(m))
    need(len(v)==stats['classes']and sum(v.values())==stats['labeled'])
    return v,stats
def narrow(tmp,masks,jobs,write,deep):
    if write:agree('narrow.txt',batch.combine(masks),True)
    table=read('narrow.txt')
    core=(F/'evidence'/'cores.txt').read_bytes().splitlines()
    rows=[]
    need(len(core)==12)
    for i,(s,w)in enumerate(zip(core,table.splitlines(),strict=True)):
        x,n=s.split();h=w.split()
        j,m,a,b,r,t,ok=map(int,h[1:])
        need(h[0]==b'S'and (j,m,a,b,ok)==(i,int(x,16).bit_count(),int(n),len(masks),0))
        need(r>=0 and t>=0 and (m==35 or r==0)and a*b>=r+t)
        rows.append([a*b,r,t])
    if deep:
        v=batch.solve(compile_cpp('narrow',tmp),masks,jobs)
        need(batch.plain(v)==table)
    return dict(products=sum(t[0]for t in rows),intersection17=sum(t[1]for t in rows),
                intersection18=sum(t[2]for t in rows))
def matching(tmp,masks,quick,write):
    import math
    scores.test()
    hist=Counter(map(scores.score,masks))
    floor=min(hist)
    need(floor==5648)
    cap=11400-floor
    more,c=scores.extra(cap)
    need(min(more.values())>=floor and all(isinstance(x,int)for x in more))
    need(all(x not in masks and scores.score(x)==g<=cap for x,g in more.items()))
    rare={m for m in masks if scores.score(m)<=cap}|set(more)
    data=batch.text(rare)
    agree('light38.txt',data,write)
    rv=sorted(rare)
    for m in rv:
        need(0<m<1<<256 and m.bit_count()==38 and O.canonical(m)[0]==m and all(m&q for q in O.B))
    if not quick:
        r=subprocess.run([str(compile_cpp('balanced',tmp))],input=data,capture_output=True,timeout=300)
        need(not r.returncode and not r.stderr,r.stderr[-300:])
        agree('balanced.txt',r.stdout.replace(b'\r\n',b'\n'),write)
    x=read('balanced.txt').splitlines();end=x.pop().split()
    need(end[0]==b'R'and int(end[1])==len(rv)and int(end[2])==len(x)and int(end[4])==0)
    # Independently rederive every pair and count every alignment by
    # the factorials of repeated axis / letter counts.
    table={}
    def shape(m,inv):
        return tuple(sorted(tuple(sorted(19-v if inv else v for v in row))for row in O.counts(m)))
    lex=[shape(m,False)for m in rv]
    cost=list(map(scores.score,rv))
    for i,a in enumerate(rv):
        if cost[i]>5700:continue
        target=shape(a,True)
        n=math.prod(math.factorial(k)for v in(target,*target)for k in Counter(v).values())
        for j,b in enumerate(rv):
            if (cost[j],j)>=(cost[i],i)and cost[i]+cost[j]<=11400 and lex[j]==target:
                table[i,j]=(cost[i],cost[j],n,0)
    pairs=len(table);total=0
    for l in x:
        z,i,j,a,b,n,f=l.split()
        need(z==b'S'and table.pop((int(i),int(j)))==tuple(map(int,[a,b,n,f])))
        total+=int(n)
    need(not table and int(end[3])==total)
    return dict(floor=floor,cap=cap,extended_min=min(more.values()),extension_roots=len(c),
                candidates=sum(c.values()),extended=len(more),light=len(rv),pairs=pairs,attempts=total,
                minimal_histogram=hist)
def top(tmp,quick):
    if not quick:need(upper.cost_run(compile_cpp('cost85',tmp))==read('cost85.txt'))
    v=upper.audit()
    need(encode(v)==read('types85.json'))
    return dict(sizes=v['expansion']['size'],types=len(v['orbits']['types']),
                named=v['orbits']['all_pairs'],frontier=len(v['cost']))
def deep_search(tmp,jobs):
    print('Regenerating pairs for s=57',flush=True)
    a=(F/'evidence'/'covers.txt').read_bytes()
    need(cross(A.build('pairs',tmp),a,jobs,57)==read('pairs57.txt'))
    inv,line=reverse.replay(compile_cpp('dual57',tmp),jobs)
    need(inv==read('dual57.txt')and line==lzma.decompress(read('extra57.txt.xz')))
    print('Regenerating every size-38 slice',flush=True)
    files=generate(compile_cpp('complete38',tmp),Path(tmp),jobs)
    def digest(u):
        h=hashlib.sha256()
        for p in u:h.update(lzma.decompress(p.read_bytes()))
        return h.hexdigest()
    need(digest(files)==digest(scores.complete()))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    for x in ('write','quick','deep'):group.add_argument('--'+x,action='store_true')
    parser.add_argument('--jobs',type=int,default=3)
    a=parser.parse_args()
    need(__debug__ and 1<=a.jobs<=16)
    want={}if a.write else json.loads(LOCK.read_bytes())
    if not a.write:need(sources()==want['sources'])
    out={};start=time.monotonic()
    def put(k,v):
        out[k]=json.loads(encode(v))
        if not a.write:need(want[k]==out[k],k)
        print('PASS',k,round(time.monotonic()-start,2),'s',flush=True)
    with tempfile.TemporaryDirectory()as tmp:
        put('pairs',pairs())
        masks,s=catalog(tmp,a.quick,a.write)
        put('minimal',s)
        put('narrow',narrow(tmp,masks,a.jobs,a.write,a.deep))
        put('balanced',matching(tmp,masks,a.quick,a.write))
        put('upper',top(tmp,a.quick))
        if not a.quick:put('formal',formal('Score.lean',11))
        if a.deep:deep_search(tmp,a.jobs)
    put('bounds',[77,85])
    put('sources',sources())
    if a.write:LOCK.write_bytes(encode(out))
    if not a.quick:need(encode(out)==LOCK.read_bytes())
    print('PASS',sha(LOCK))
if __name__=='__main__':main()
