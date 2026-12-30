"""Reconstruct a through growth table from complete rows at adaptively chosen sets.
Assumes all subsets are reachable, all prefixes can finish, and each column
is closed under intersection and union. The learner never reads the hidden table.
"""
from itertools import combinations
from math import comb
import json,sys,argparse
from pathlib import Path

def need(ok,msg):
    if not ok:raise ValueError(msg)

def bits(x):
    while x:
        q=x&-x;yield q;x^=q

def subsets(x):
    t=x
    while True:
        yield t
        if not t:break
        t=(t-1)&x

def check(W):
    n=len(W).bit_length()-1;u=(1<<n)-1
    need(len(W)==u+1 and 1<=n<=16,'one to sixteen events, table indexed by mask')
    need(all(type(t) is int and 0<=t<=u and not x&t and (t or x==u)
             for x,t in enumerate(W)),'illegal mask, repeated event or non-final sink')
    incoming={0}|{x|v for x,t in enumerate(W) for v in bits(t)}
    need(len(incoming)==len(W),'missing subset')
    for e in bits(u):
        T=u^e
        need(W[0]&e and W[T]&e,'unrealized endpoints')
        # Recover the least accepted set containing each point.
        S={x:T for x in bits(T)}
        for y in subsets(T):
            if W[y]&e:
                for x in bits(y):S[x]&=y
        for y in subsets(T):
            need(bool(W[y]&e)==all(not S[x]&~y for x in bits(y)),'column is not meet/join closed')
    return n

def learn(n,read,method='core'):
    """read(X) returns the mask of ALL enabled fresh events at X.
    All identities in this implementation are one-hot bits.
    """
    need(type(n) is int and 1<=n<=16,'unsupported size')
    need(method in ('core','three'),'unknown algorithm')
    U=(1<<n)-1
    known={0:U,U:0}
    for e in bits(U):known[U^e]=e
    groups=[]
    def batch(s):
        calls=[]
        for x in sorted(set(s)-known.keys()):
            r=read(x)
            need(type(r) is int and 0<r<=U and not x&r,'bad reply')
            calls.append((x,r))
            known[x]=r
        groups.append(calls)
    batch([*bits(U),*(U^a^b for a,b in combinations(bits(U),2))])
    def permits(x,e):return bool(known[x]&e)
    part={}
    for e in bits(U):
        V=U^e
        R=sum(x for x in bits(V) if not permits(x,e))
        B=sum(y for y in bits(V) if not permits(V^y,e))
        C=R&B if method=='core' else B
        A=R&~B
        D=B&~C
        part[e]=C,A,D
    for e,f in combinations(bits(U),2):
        need(any(permits(U^e^f,i) for i in (e,f)) and
             (permits(e,f) or permits(f,e)),'two-way obstruction')
    Q=set()
    # The whole middle column is read with all sinks included and
    # all source-only points excluded. Its two ends are already known.
    for e,(C,A,D) in part.items():
        for Z in subsets(C):
            if Z and Z!=C:Q.add(Z|D)
    need(not any(U^x in Q for x in Q) and 0 not in Q,'complement conflict')
    batch(Q)
    J={}
    for e,(C,A,D) in part.items():
        J[e]={i:0 for i in bits(U^e)}
        for x in bits(C):J[e][x]=C
        for Z in subsets(C):
            if not Z or Z==C or permits(Z|D,e):
                for x in bits(Z):J[e][x]&=Z
    # Add x as a source to the largest internal ideal avoiding y.
    # Dually omit a sink y from the smallest internal ideal containing x.
    def border():
        for e,(C,A,D) in part.items():
            for y in bits(C):
                z=D|sum(j for j in bits(C) if not J[e][j]&y)
                for x in bits(A):yield e,x,y,z|x
            for x in bits(C):
                for y in bits(D):yield e,x,y,J[e][x]|(D^y)
    def corners():
        for e,(C,A,D) in part.items():
            for x in bits(A):
                for y in bits(D):yield e,x,y,x|J[e][x]|(D^y)
    def reveal(edges):
        batch(z for _,_,_,z in edges)
        for e,x,y,z in edges:
            if not permits(z,e):J[e][x]|=y
    reveal(list(border()))
    if method=='core':reveal(list(corners()))
    W=[sum(e for e in bits(U^z) if all(not J[e][x]&~z for x in bits(z))) for z in range(U+1)]
    need(all(W[x]==v for x,v in known.items()),'observations inconsistent with the promise')
    return dict(n=n,method=method,phases=groups,partitions=part,
                queries=sum(map(len,groups)),bulk=len(Q),table=W,
                implications={e:{x:y&~x for x,y in row.items()} for e,row in J.items()})

def replay(W,method):
    n=check(W)
    q=two(n,W.__getitem__) if method=='two' else learn(n,W.__getitem__,method)
    need(q['table']==list(W),'incorrect reconstruction')
    return q

def closure(V,F):
    """Smallest lattice containing F. Empty set and V must be present."""
    need(0 in F and V in F,'missing endpoints')
    M={x:V for x in bits(V)}
    for y in F:
        for x in bits(y):M[x]&=y
    return {y for y in subsets(V) if all(not M[x]&~y for x in bits(y))}

def two(n,read):
    """Even rows and the co-singletons first. Ask only unresolved odd rows next.
    A conservative test may leave some redundant queries in the second batch.
    """
    need(type(n) is int and 1<=n<=16,'unsupported size')
    U=(1<<n)-1
    K={0:U,U:0}
    for e in bits(U):K[U^e]=e
    batches=[]
    def ask(X):
        q=[]
        for t in sorted(set(X)-K.keys()):
            v=read(t)
            need(type(v) is int and 0<v<=U and not t&v,'impossible reply')
            K[t]=v
            q.append((t,v))
        batches.append(q)
    ask({x for x in range(U+1) if not x.bit_count()%2}|
        {U^a^b for a,b in combinations(bits(U),2)})
    positive=set()
    bulk=set();border=set()
    domination=set()
    sizes={}
    candidates=set()
    for e in bits(U):
        V=U^e
        G=closure(V,{x for x,t in K.items() if t&e})
        positive.update((x,e) for x in G)
        B=sum(x for x in bits(V) if not K[V^x]&e)
        domination.update(subsets(B))
        # The minimal missing equivalence classes encode the exceptional sets.
        low={z for z in G if sum(z|j in G for j in bits(V^z))<=1}
        q=n-1
        need(len(low)<=max((q-2*k+1)*(1<<k) for k in range(q//2+1)),'boundary bound')
        sizes[e]=[len(G),len(low)]
        least={j:V for j in bits(V)}
        for t in G:
            for j in bits(t):least[j]&=t
        for X in subsets(V):
            if X in K or X in G:continue
            outside=X&~B
            if not outside:
                bulk.add(X)
            elif outside.bit_count()==1 and X^outside in low:
                border.add(X)
            else:continue
            # Optional reduction: adding X to the current generated lattice
            # would force these single-step neighbours by intersection/union.
            can=True
            for j in bits(V^X):
                if (not K[X|j]&e and
                    not least[j]&~(X|j)):
                    can=False;break
            if can:candidates.add(X)
    need(not any(U^x in domination for x in domination),'complementary witnesses')
    ask(candidates)
    W=[K[x] if x in K else sum(e for e in bits(U^x) if (x,e) in positive)
       for x in range(U+1)]
    need(all(W[x]==v for x,v in K.items()),'incompatible replies')
    return dict(n=n,method='two',phases=batches,queries=sum(map(len,batches)),
        bulk=len(bulk),border=len(border),overlap=len(border&bulk),
        pruned=len(bulk|border)-len(candidates),dominance=len(domination),sizes=sizes,table=W)
