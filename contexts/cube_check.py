"""Independent small truth-table and anchor checks. No SAT solver here."""
from itertools import combinations,product
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
from cube import cube
from exposure import Expose,G,C,X,Y,H,S,R,P,support
from prime_grouped import dag


def forbidden(i,j,a,b):
    return bool((a&b) and not (a|b)&~(i^j))


def small(n):
    N=1<<n
    rows=range(1,N)
    counts=[0]*(N+1)
    def explore(prefix):
        x=len(prefix)
        counts[x]+=1
        if x==N:raise ValueError(prefix)
        for m in rows:
            if not any(forbidden(i,x,a,m) for i,a in enumerate(prefix)):
                explore(prefix+[m])
    explore([])
    print('Cube direct search',n,'surviving prefixes',counts)


def hashes():
    cert=json.loads(Path(__file__).with_name('cube_cases.json').read_text())
    expected={(n,k,None,None) for n in range(2,6) for k in range(1,n//2+1) if (n,k)!=(5,1)}
    expected|={(5,1,t,c) for t,c in product(range(1,5),range(2))}
    assert {tuple(t[:4]) for t in cert}==expected and len(cert)==len(expected)
    stats=Counter()
    with TemporaryDirectory() as d:
        path=Path(d)/'x.cnf'
        for n,k,t,c,count,derived,hints,digest in cert:
            f,Z=cube(n,k,t,c)
            f.write(path)
            assert len(f.clauses)==count and f.n==(1<<n)*n
            assert sha256(path.read_bytes()).hexdigest()==digest
            assert derived>0 and hints>0
            stats[n]+=1
            # Independent reconstruction of every pair constraint.
            wanted=[]
            for i,j in combinations(range(1<<n),2):
                same=[b for b in range(n) if ((i>>b)&1)==((j>>b)&1)]
                for b in range(n):
                    if b in same:continue
                    row={-Z[i][b],-Z[j][b]}
                    row.update(Z[v][a] for a in same for v in (i,j))
                    wanted.append(frozenset(row))
            start=(1<<n)*len(list(combinations(range(n),k-1)))+n
            actual=[frozenset(map(int,r.split()[:-1])) for r in f.clauses[start:start+len(wanted)]]
            assert Counter(wanted)==Counter(actual)
    print('Cube input digests, pair clauses, split coverage',sorted(stats.items()))


def alignment(variant):
    B=Expose(2,2,variant)
    L,_=dag(B)
    def local(o,x,c):
        return (G[o],)+((C[o],) if c else ())+tuple((X,Y)[o](i) for i in sorted(x))
    def run(U,seq):
        keys=[]
        for e in seq:
            assert e in L[U]
            keys.append(B.views(e,U)[1])
            U=U|{e}
        return U,keys
    empty=frozenset()
    masks=[support(x,2) for x in range(4)]
    rows=lambda o:[local(o,x,c) for x,c in product(masks,range(2))]
    same=different=0
    for o in (0,1):
        for u,v in product(rows(o),repeat=2):
            U,_=run(empty,u)
            V,_=run(empty,v)
            W=U|V
            assert run(U,sorted(W-U))[0]==run(V,sorted(W-V))[0]==W
            same+=1
        for u,u1,v,v1 in product(rows(o),rows(o),rows(1-o),rows(1-o)):
            U,_=run(empty,u)
            U1,_=run(empty,u1)
            V,_=run(empty,v)
            V1,_=run(empty,v1)
            A,k1=run(U,v)
            _,k2=run(U1,v)
            D,k3=run(V,u)
            _,k4=run(V1,u)
            assert A==D and k1==k2 and k3==k4
            different+=1
    tests=0
    for u0,u1,v0,v1 in product(rows(0),rows(0),rows(1),rows(1)):
        a,b,d,c=map(frozenset,(u0,u1,v0,v1))
        if (a^b)&set(C) or (c^d)&set(C):continue
        for j,k in product(range(2),repeat=2):
            if not (X(j) in b-a and Y(k) in c-d):continue
            pick=((S(j),) if j else ())+(R(k),)
            # After alignment the centre has b,c, not a,c or b,d.
            AC,w1=run(a,v1)
            BC,w2=run(b,v1)
            BD,w3=run(d,u1)
            BC2,w4=run(c,u1)
            assert BC==BC2 and w1==w2 and w3==w4
            early=(G[1],)+pick+v1[1:]
            AC1,r1=run(AC,pick)
            AC2,e1=run(a,early)
            BC3,e2=run(b,early)
            BD1,r2=run(BD,pick)
            assert AC1==AC2 and e1==e2 and r1==r2
            tail=() if variant else sorted(B.x-b)
            F,z1=run(BC3,tail)
            F1,z2=run(BD1,tail)
            assert z1==z2 and P(k) not in F|F1
            assert B.views(P(k),F)[0]==B.views(P(k),F1)[0]
            assert P(k) not in L[F] and P(k) in L[F1]
            tests+=1
    print('Cube alignment',int(variant),'same, opposite, distinguished',same,different,tests)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for n in (1,2,3):small(n)
    hashes()
    alignment(False)
    alignment(True)


if __name__=='__main__':check()
