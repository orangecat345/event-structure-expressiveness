"""Process completed slices incrementally, or in one reproducible run.
No partial files are needed to replay the final result.
"""
from scores import current,complete,score,dump,extra,load,rooted,O,test
from survey import F,K,H,E,compile_cpp,need,hashlib,concurrent,subprocess,time,tempfile,lzma,os,sys,argparse
from collections import Counter
from itertools import combinations
R=K/'scratch'/'solve38'/'parts'
def canon(exe,data):
    ret=subprocess.run([str(exe)],input=data,capture_output=True,timeout=7200)
    need(not ret.returncode and not ret.stderr,ret.stderr[-200:])
    lines=ret.stdout.splitlines()
    tag,n,k=lines.pop().split()
    need(tag==b'R'and int(n)==data.count(b'\n')and int(k)==len(lines))
    a={int(s,16):int(v)for s,v in (x.split()for x in lines)}
    need(len(a)==len(lines)and all(m.bit_count()==38 and 7962624%v==0 for m,v in a.items()))
    return a
def subset(paths):
    for p in paths:
        yield from lzma.decompress(p.read_bytes()).splitlines(keepends=True)
def process(exe,paths,root=None):
    # Check grouping, even if the batch is incomplete.
    todo=set()
    if root is not None:
        for t in root:
            w=t.bit_count()
            for r in range(w,19):
                for c in range(10 if r<=16 else 9,(38-r)//2+1):
                    for h in combinations(O.L.bits(t),r-w):
                        todo.add((r,c,t,O.L.indices(h)))
    stats=[0]*6;total=len(todo);count=0
    wins=[];buf=bytearray();allm={}
    def flush():
        if not buf:return
        if exe is None:buf.clear();return
        a=canon(exe,buf)
        for m,v in a.items():
            need(allm.setdefault(m,v)==v)
        buf.clear()
    for line in subset(paths):
        need(line.endswith(b'\n')and b'\r'not in line)
        a=line.split()
        if a[0]==b'W':
            p,q,b,d=seq=[int(x,16)for x in a[1:]]
            wt=list(map(int.bit_count,seq))
            need(all(0<x<1<<64 for x in seq)and wt==sorted(wt)and sum(wt)==38)
            wins.append((wt[0]+wt[1],wt[2],p|q,p&q))
            buf.extend(line)
            if len(buf)>8_000_000:flush()
        else:
            need(a[0]==b'S'and len(a)==11)
            key=int(a[1]),int(a[2]),int(a[3],16),int(a[4],16)
            if root is not None:todo.remove(key)
            f=list(map(int,a[5:]))
            need(f[0]>=f[1]>=0 and min(f[2:])>=0 and f[-2]>=f[-1]==len(wins))
            need(all(x==key for x in wins));wins.clear()
            stats=[x+y for x,y in zip(stats,f)];count+=1
    need(not todo and not wins)
    flush()
    if root is not None:need(total==count)
    return allm,dict(rows=count,counts=stats,classes=len(allm),labeled=sum(allm.values()))
def library(exe):
    root=[int(x.split()[0],16)for x in(F/'evidence'/'roots.txt').read_bytes().splitlines()]
    need(len(root)==13362)
    data,summary=process(exe,complete(),root)
    print('complete',summary,flush=True)
    return data,summary
def text(masks):
    return ''.join(f'{m:064x} {score(m)}\n'for m in sorted(masks)).encode('ascii')
def solve(exe,masks,jobs,indices=range(12)):
    start=time.monotonic()
    cores=(F/'evidence'/'cores.txt')
    expected=[(int(s,16).bit_count(),int(n))for s,n in(q.split()for q in cores.read_bytes().splitlines())]
    data=text(masks)
    def group(i):
        ret=subprocess.run([str(exe),str(cores),str(i),str(i+1)],input=data,capture_output=True,timeout=24000)
        need(not ret.returncode and not ret.stderr,ret.stderr[-200:])
        z=ret.stdout.replace(b'\r\n',b'\n')
        if z.startswith(b'P'):
            R.mkdir(parents=True,exist_ok=True)
            (R/('open-'+str(i)+'-'+hashlib.sha256(data).hexdigest()[:12]+'.txt')).write_bytes(z)
            raise ValueError('possible cases need analysis')
        tag,idx,k,n,s,c17,c18,opens=z.split()
        need(tag==b'S'and int(idx)==i and (int(k),int(n))==expected[i]and int(s)==len(masks)and int(opens)==0)
        print('intersection',i,int(c17),int(c18),'elapsed',round(time.monotonic()-start),flush=True)
        return list(map(int,[idx,k,n,s,c17,c18,opens]))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as p:
        return list(p.map(group,indices))
def plain(rows):
    return ''.join('S '+' '.join(map(str,line))+'\n'for line in rows).encode('ascii')
def proofs(paths,jobs):
    R.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory()as temp:
        x=compile_cpp('normalize',temp)
        a,b=process(x,paths)
        print('normalized',b,'min',min(map(score,a)),flush=True)
        for m in sorted(a)[::max(1,len(a)//500)]:
            need(O.canonical(m)==(m,a[m])and O.minimal(m))
        old=set()
        for p in sorted(R.glob('*.ok')):
            prev=set(load(p.with_suffix('.txt')))
            need(not(old&prev))
            old.update(prev)
        new=set(a)-old
        print('new',len(new),'old',len(old),'missing',len(old-set(a)),flush=True)
        need(not(old-set(a)))
        if not new:return
        data=text(new)
        job=R/hashlib.sha256(data).hexdigest()[:12]
        job.with_suffix('.txt').write_bytes(data)
        result=solve(compile_cpp('narrow',temp),new,jobs)
        job.with_suffix('.ok').write_bytes(plain(result))
def combine(masks):
    z=set();total=None
    for p in sorted(R.glob('*.ok')):
        b=p.with_suffix('.txt').read_bytes()
        need(p.stem==hashlib.sha256(b).hexdigest()[:12])
        u=set(load(p.with_suffix('.txt')))
        need(not(z&u)and b==text(u))
        z.update(u)
        rows=[list(map(int,q.split()[1:]))for q in p.read_bytes().splitlines()]
        need(len(rows)==12 and all(h[0]==i and h[3]==len(u) for i,h in enumerate(rows)))
        if total is None:total=rows
        else:
            for a,d in zip(total,rows):
                need(a[:3]==d[:3])
                a[3:]=[x+y for x,y in zip(a[3:],d[3:])]
    need(z==set(masks))
    return plain(total)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--end',type=int)
    a=p.parse_args()
    proofs([f for f in current()if a.end is None or int(f.stem)<a.end],a.jobs)
