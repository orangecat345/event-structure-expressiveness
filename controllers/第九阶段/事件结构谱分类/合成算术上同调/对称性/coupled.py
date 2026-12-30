"""Orientation vectors for linked lane symmetries.
No enumeration of schedules or support templates.
"""
from itertools import product
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import torsion as T
from basis import need
import json

def all_groups(q):
    need(q in (1,2,3),'small dimension')
    P=T.P
    base=[[P.index(T.compose(p,r))for r in P]for p in P]
    V=list(product(range(6),repeat=q))
    index={x:i for i,x in enumerate(V)}
    mul=[[index[tuple(base[a][b]for a,b in zip(x,y))]for y in V]for x in V]
    known={frozenset([0]):()}
    todo=list(known)
    for H in todo:
        free=set(range(len(V)))-H
        while free:
            j=min(free);free.difference_update(mul[t][j]for t in H)
            gen=(*known[H],j)
            queue=list(H);K=set(H)
            for x in queue:
                for y in gen:
                    u=mul[x][y]
                    if u not in K:K.add(u);queue.append(u)
            K=frozenset(K)
            if K not in known:known[K]=gen;todo.append(K)
    for H in known:
        need(all(mul[x][y]in H for x in H for y in H),'closure')
        yield [V[i]for i in sorted(H)]

@lru_cache(None)
def act(g,x):return tuple(T.act(T.P[p],i)for p,i in zip(g,x))
def sub(x,y):return tuple((a-b)%3 for a,b in zip(x,y))
def subtract(V,x):return {sub(y,x)for y in V}
def rank(n):
    r=0
    while n>1 and n%3==0:n//=3;r+=1
    need(n==1,'rank')
    return r
def orientation(H):
    q=len(H[0]);zero=(0,)*q
    V=list(product(range(3),repeat=q))
    def sig(g):return tuple(T.sign(T.P[t])for t in g)
    N={act(g,zero)for g in H if sig(g)==(1,)*q}
    rep={sig(g):g for g in H}
    need(len(N)*len(rep)==len(H),'projection')
    r=rank(len(N))
    # Average the orbit of zero modulo N. Division by a power of two in F3.
    a=pow(len(rep),-1,3)
    v=tuple(a*sum(act(g,zero)[i] for g in rep.values())%3 for i in range(q))
    small=frozenset(act(g,v)for g in H)
    need(subtract(small,v)==N and min(len({act(g,x)for g in H})for x in V)==3**r,
         'lower or lift')
    return r,small

def fibers(O):
    q=len(next(iter(O)))
    Q=[O];seen={O}
    for V in Q:
        for i in range(q):
            for a in range(3):
                L=frozenset(x for x in V if x[i]==a)
                if L and L not in seen:seen.add(L);Q.append(L)
    return Q
def fixed(V):return tuple(i for i,p in enumerate(zip(*V))if len(set(p))==1)
def bound(O,m,c):
    n=len(next(iter(O)));r=rank(len(O))
    X=fibers(O)
    price=sum(m**len(fixed(V))*c**(n-len(fixed(V)))for V in X)
    need(price*(m-c)**r<=m**n*(3*m)**r,'rank upper bound')
    return price
def controller(O,H):
    S=fibers(O)
    q=len(next(iter(O)))
    def nexts(V,i,a):
        return frozenset(x for x in V if x[i]==a)or V
    for V in S:
        for i in range(q):
            need(len({x[i]for x in V})in (1,3),'not affine')
        for g in H:
            W=frozenset(act(g,x)for x in V)
            need(W in S and fixed(V)==fixed(W),'not stable')
            for i,a in product(range(q),range(3)):
                L=nexts(V,i,a)
                need(i in fixed(L)and frozenset(act(g,x)for x in L)==nexts(
                    W,i,T.act(T.P[g[i]],a)),'online step')
    return len(S)
def census(q):
    n=Counter();shapes={};tested=0
    for H in all_groups(q):
        r,O=orientation(H)
        n[r]+=1
        zero=subtract(O,next(iter(O)))
        shape=tuple(sorted(zero))
        if shape not in shapes:
            shapes[shape]=(bound(O,43,3),bound(O,50,1),len(fibers(O)))
        key=(bound(O,43,3),bound(O,50,1),len(fibers(O)))
        need(shapes[shape]==key,'choice of origin affected count')
        if q<=2:controller(O,H);tested+=1
    return dict(copies=q,subgroups=sum(n.values()),by_rank=dict(n),spaces=len(shapes),
                tested=tested,prices=sorted(set(shapes.values())))
def audit():
    a=[census(i)for i in (1,2,3)]
    diag=[tuple([i]*3)for i in range(6)]
    r,O=orientation(diag)
    need(r==1 and controller(O,diag)==4 and bound(O,43,3)==3*43**3+27,'diagonal')
    mixed=[g for g in product(range(6),repeat=3)
           if len({T.sign(T.P[x])for x in g})==1 and sum(T.beta(T.P[x])for x in g)%3==0]
    r,W=orientation(mixed)
    need(r==2 and controller(W,mixed)==19,'plane')
    return dict(census=a,plane=dict(group=len(mixed),states=[bound(W,43,3),bound(W,50,1)]))
if __name__=='__main__':print(json.dumps(audit(),indent=2))
