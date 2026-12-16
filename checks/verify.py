"""Exact finite checks for the accompanying note. Python 3.10+, standard library."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path
import json

def rank(rows):
    pivots={}
    for row in rows:
        v=list(map(Q,row))
        for i in range(len(v)):
            a=v[i]
            if not a: continue
            if i not in pivots:
                pivots[i]=[x/a for x in v]
                break
            v=[x-a*y for x,y in zip(v,pivots[i])]
    return len(pivots)

def clock(n):
    xs=[Q(i,n+1) for i in range(1,n+1)]
    A=[[int(t+1-u==1) for u in xs] for t in xs]
    assert rank(A)==n and all(sum(r)==1 for r in A)
    return n

def push(P,f):
    M=defaultdict(Q)
    for w,p in P.items():
        if p:M[f(w)]+=p
    return dict(M)

def joint(d,mix):
    X=list(product(range(d),repeat=3))
    P={}; U={}; D={}
    for t,b in product(X,repeat=2):
        z=tuple((y-x)%d for x,y in zip(t,b))
        U[t,b]=Q(1,d**6)
        D[t,b]=Q(int(len(set(z))==1),d**4)
        P[t,b]=mix*D[t,b]+(1-mix)*U[t,b]
    assert sum(P.values())==1
    for i in (0,1):
        assert push(P,lambda w:w[i])==push(U,lambda w:w[i])
    for i in range(3):
        assert push(P,lambda w:(w[0][i],w[1][i]))==push(U,lambda w:(w[0][i],w[1][i]))
    decode=lambda w:tuple((b-t)%d for t,b in zip(*w))
    H=push(P,decode)
    assert all(H.get(z,0)==mix*Q(int(len(set(z))==1),d)+(1-mix)*Q(1,d**3) for z in X)
    assert sum(x*x for x in D.values())==Q(1,d**4)
    # Decode the first party with e_last -> -sum e_i and discard last
    # at the remaining parties. This kills the uniform component.
    for i,j,k in product(range(d-1),repeat=3):
        assert H.get((i,j,k),0)-H.get((d-1,j,k),0)==mix*Q(int(i==j==k),d)
    ranks=[]
    pairs=list(product(range(d),repeat=2))
    for i in range(3):
        M=[[Q(0)]*len(pairs)**2 for _ in pairs]
        for (t,b),p in P.items():
            a=[x*d+y for x,y in zip(t,b)]
            r=a.pop(i)
            M[r][a[0]*d*d+a[1]]=p
        ranks.append(rank(M))
    assert ranks==[d if mix else 1]*3
    agree=sum(v for k,v in H.items() if len(set(k))==1)
    assert agree==mix+(1-mix)*Q(1,d*d)
    return dict(d=d,mix=str(mix),support=sum(v>0 for v in P.values()),
                cut_ranks=ranks,agreement=str(agree))

def timeout():
    law=defaultdict(Q)
    for (r,p),(d,q) in product([(2,2),(12,2),(24,1)],[(4,5),(10,4),(19,1)]):
        w=''
        for _,e in sorted([(r,'r'),(r+d,'d'),(10,'1'),(20,'2')]):
            w+=e
            if e=='d':break
            if e=='2':
                w+='z'
                break
        law[w]+=Q(p*q,50)
    assert sum(law.values())==1 and len(law)==6
    P=lambda h:sum(p for w,p in law.items() if w.startswith(h))
    S=[P(h+'d')/P(h) for h in ('r1','1r')]
    A=[[s,1-s] for s in S]
    assert S==[Q(4,5),Q(1,2)] and rank(A)==2
    assert sum(p for w,p in law.items() if w.endswith('d'))==Q(14,25)
    # Prefix kernel construction, including stopping.
    for w,p in law.items():
        mass=Q(1)
        for j in range(len(w)):
            mass*=P(w[:j+1])/P(w[:j])
        mass*=law[w]/P(w)
        assert mass==p
    return dict(law={w:str(p) for w,p in sorted(law.items())},success=list(map(str,S)),rank=rank(A))

def wait(n):
    # Rate j log(2), unit sampling step, uniform mixing.
    S=lambda t:sum(Q(1,2**(j*t)) for j in range(1,n+1))/n
    H=[[S(i+j)/S(i) for j in range(n)] for i in range(n)]
    D=[[int(Q(i,n+1)+1-Q(2*j+1,2*(n+1))<1)
        for j in range(1,n+1)] for i in range(1,n+1)]
    assert rank(H)==rank(D)==n
    return n


def check():
    data=dict(wait_ranks=[wait(i) for i in range(1,9)],timeout=timeout(),clock_ranks=[clock(n) for n in (2,3,4,8,16,32,64)],
              tensors=[joint(d,x) for d,x in product((2,3,4),(Q(0),Q(1,2),Q(1)))])
    return json.dumps(data,indent=2,sort_keys=True)+'\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    result=check()
    path=Path(__file__).with_name('results.json')
    if path.exists():
        if path.read_text(encoding='utf-8')!=result:raise RuntimeError('Reference output differs')
    else:path.write_bytes(result.encode())
    print('PASS: 8 waiting-time pairs, timeout, 7 timed cuts, 9 joint laws with all three site cuts')
