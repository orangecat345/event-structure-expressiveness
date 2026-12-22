"""Flip test H. Replay finite prices and the arithmetic of the power bounds."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from collections import defaultdict
import json,lzma
from two import check_proof,words,diamonds,data,replay,Formula
from translate import flat,pure
from models import populations

L=words(['ab','acb','ba','cab'])
D=diamonds(L)
G={'a':'','b':'c','c':''}
U={'a':'','b':'','c':'a'}
ONE=['0012101011']
TWO=['0120313133','1032232300']
ROLES=['','a','b','c','ab','ac']
ARCS={0:1,2:4,3:5}
ROOT=Path(__file__).resolve().parent


def lower_instance(n,K):
    """Only the a steps, the two local tests and the root grid are retained."""
    assert K>=2**n
    f=Formula()
    states=list(product(range(6),repeat=n))
    cols=range(K)
    bits={(p,c):(f.var(),f.var()) for p,c in product(range(n),cols)}
    z={}
    for s in states:
        z[s]=[f.var() for c in cols]
        f.add(*z[s])
        f.amo(z[s])
        if all(x in (0,2) for x in s):
            f.add(z[s][sum((x==2)<<p for p,x in enumerate(s))])
        for p,x in enumerate(s):
            for c,v in enumerate(z[s]):
                a,b=bits[p,c]
                if x in (0,1):f.add(-v,-a)
                if x in (2,4):f.add(-v,a)
                if x==3:f.add(-v,-b)
                if x==5:f.add(-v,b)
    out={(p,c):[f.var() for _ in cols] for p,c in product(range(n),cols)}
    for row in out.values():f.add(*row)
    for s in states:
        for p,x in enumerate(s):
            if x not in ARCS:continue
            dest=s[:p]+(ARCS[x],)+s[p+1:]
            for c,v in enumerate(z[s]):
                for d,t in enumerate(out[p,c]):f.add(-v,-t,z[dest][d])
    return f


def weights():
    d0,d1=F(7,12),F(2,7)
    h0,h1=F(9,20),F(23,100)
    z=F(11,20)
    assert (1-d0)*(2-h0-h1)==(1-d1)*(1-h1)==min(1-h0,1-h1)==z
    assert d0*h0==F(21,80) and d1*h1==F(23,350)
    lo=[7416,5123,2563]
    assert all(F(i,10000)**2<w for i,w in zip(lo,[z,d0*h0,d1*h1]))
    assert 2*lo[0]+lo[1]+lo[2]==22518


def replay_box(n,rows):
    """Exercise both choices of test and every simultaneous a update."""
    _,seq,_,_=data(L,D)
    role=[[int(row[seq.index(x)]) for x in ROLES] for row in rows]
    A={}
    for line in role:
        for x,y in ARCS.items():assert A.setdefault(line[x],line[y])==line[y]
    # Input digits: 0=R, 1=B, 2=C, 3=U. Each has one of two tests.
    reps=[0,2,3,5]
    samples=[]
    labels=defaultdict(dict)
    for r in product(range(len(role)),repeat=n):
        for values in product(range(4),repeat=n):
            q=tuple(role[t][reps[x]] for t,x in zip(r,values))
            B=tuple(x>=2 for x in values)
            samples.append((r,values,q,B))
            for i,x in enumerate(values):
                assert labels[q].setdefault((i,B[i]),x%2)==x%2
    inputs=set()
    outputs={}
    updates=0
    for r,v,q,B in samples:
        assert (q,B) not in inputs
        inputs.add((q,B))
        may=[j for j in range(n) if not B[j] and labels[q].get((j,True))==0]
        for mask in range(1<<len(may)):
            J={j for t,j in enumerate(may) if mask>>t&1}
            dest=tuple(A[c] if j in J else c for j,c in enumerate(q))
            for i,x in enumerate(v):
                assert labels[dest][i,B[i]]==x%2
                if (i,True) in labels[q]:
                    assert labels[dest][i,True]==(labels[q][i,True]^(i in J))
            assert outputs.setdefault((r,B,dest),(v,J))==(v,J)
            updates+=1
    return len(labels),len(samples),updates


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    assert D=={('','a','b'),('','a','c')}
    assert replay(L,D,ONE,G,U)==3
    assert replay(L,D,TWO,G,U)==4
    assert flat(L,D)==(None,[('forbid','cb')]) and pure(L,D) is None
    fam=populations()
    assert all(L in fam[z] for z in ('CDES','dynamic','grow'))
    assert all(L not in fam[z] for z in ('DES','BES','EBES','PES_live'))
    weights()
    f=lower_instance(2,8)
    p=json.loads(lzma.decompress((ROOT/'flip.json.xz').read_bytes()))
    check_proof(f,p)
    print('Flip: one/two starts 3/4, square strict 9, 8-code refutation variables/clauses/RUP',
          f.n,len(f.clauses),len(p))
    for kind,rows0 in enumerate((ONE,TWO),1):
        print('Flip: product of',kind,'start rows, codes/inputs/outputs',
              [replay_box(n,rows0) for n in range(1,5)])
    print('Flip: certified power lower constant > 22518/10000')


if __name__=='__main__':check()
