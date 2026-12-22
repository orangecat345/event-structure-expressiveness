"""Independent copies of the single-edge test. All observer writes can
be erased. States 0,1,2,3 in each bank mean closed, open, first, second.
Use deterministic transition selectors and reachable-code supersets.
"""
from itertools import combinations,product
from hashlib import sha256
from tempfile import TemporaryDirectory
from pathlib import Path
from square_search import Formula
import subprocess,sys

def actions(a,b):
    if a==0:yield 'G',(1,b)
    if b==0:yield 'H',(a,1)
    if a==1:
        yield 'a'+str(int(bool(b))),(2,b)
        yield 'b'+str(int(bool(b)))+str(int(b==2)),(3,b)
    if b==1:
        yield 'c'+str(int(bool(a))),(a,2)
        yield 'e'+str(int(bool(a))),(a,3)


def decisions(a,b):
    if a and not b:yield 'L',a==1
    if b and not a:yield 'R',b==1
    if a==3 and b:yield 'P',b==3


def make(n,K,w,endpoint=True):
    assert K>=1<<n and w<K
    f=Formula()
    loc=list(product(range(4),repeat=2))
    Q=range(K)
    images={h:tuple(f.var() for q in Q) for h in product(loc,repeat=n)}
    guard={}
    trans={}
    for i in range(n):
        for name in 'LRP':
            for q in Q:guard[i,name,q]=f.var()
        for name in sorted({a for h in loc for a,y in actions(*h)}):
            for q in Q:
                row=tuple(f.var() for x in Q)
                f.add(*row)
                trans[i,name,q]=row
    # The 2**n possible vectors of local decisions at left gates are
    # all attainable. Choose one code for each as its binary name.
    for i,q in product(range(n),range(1<<n)):
        f.add(guard[i,'L',q]*(1 if q>>i&1 else -1))
    for h,qs in images.items():
        f.add(*qs)
        if not endpoint or all(a==2 and b>=2 for a,b in h):
            for v in combinations(qs,w+1):f.add(*(-x for x in v))
        for i,ab in enumerate(h):
            for test,res in decisions(*ab):
                for q,var in enumerate(qs):
                    f.add(-var,guard[i,test,q]*(1 if res else -1))
            for step,ab1 in actions(*ab):
                nxt=images[h[:i]+(ab1,)+h[i+1:]]
                for q,var in enumerate(qs):
                    for y,v in enumerate(trans[i,step,q]):f.add(-var,-v,nxt[y])
    return f,images,guard,trans


def check(n,prove=False):
    K=1<<n
    f,_,_,_=make(n,K,K-1)
    with TemporaryDirectory() as d:
        path=Path(d)/'p.cnf'
        f.write(path)
        digest=sha256(path.read_bytes()).hexdigest()
        print('Local-edge width DIMACS',n,f.n,len(f.clauses),digest,flush=True)
        if prove:
            exe=Path(d)/'rup.exe'
            src=Path(__file__).resolve().parents[1]/'width3'/'rup.cpp'
            subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
            cmd=['cadical','-q','--lrat','--no-binary','--seed=0',
                 '-w',str(Path(d)/'answer'),str(path),'-']
            with subprocess.Popen(cmd,stdout=subprocess.PIPE) as p:
                try:
                    run=subprocess.run([str(exe),str(path)],stdin=p.stdout,stdout=subprocess.PIPE,
                                       encoding='ascii',timeout=300)
                    p.stdout.close()
                    status=p.wait(timeout=30)
                finally:
                    if p.poll() is None:
                        p.kill()
                        p.wait()
            if status!=20 or run.returncode or not run.stdout.startswith(f'VERIFIED initial={len(f.clauses)} '):
                raise RuntimeError((status,run.returncode,run.stdout))
            print(run.stdout.strip(),flush=True)
        return digest


def hashes(prove=False):
    expected=['58aafb7e4ed706a25e23a129609936da450816676ee816539c0749fae9deaada',
              '39191b2e9e33747d01f74e0915e33a3ad58c7770afacb8fe460287fcd6c099aa',
              'b33c3f58523144be4ce31125884377306a4836b519c1b71ead49fdf70764ed29']
    for n,digest in enumerate(expected,1):
        if check(n,prove)!=digest:raise ValueError('Unexpected DIMACS input')


if __name__=='__main__':hashes('--prove' in sys.argv)
