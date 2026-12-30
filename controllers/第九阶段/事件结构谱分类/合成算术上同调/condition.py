"""Condition registrations on a visible set K. All other inputs are observed
only by singles and pairs. Only the global number of returns m is required.
"""
from collections import Counter
from itertools import combinations
from math import comb
from fractions import Fraction as F
from basis import masks,bits,need,powers,price
from forest import skeleton,lower_upper,recover as base_recover
from rankcounts import count_log,weights

def pack(x,P):
    return sum(1<<j for j,b in enumerate(bits(P)) if b&x)

def expand(x,P):
    need(0<=x<1<<P.bit_count(),'mask outside projection')
    return sum(b for j,b in enumerate(bits(P)) if x>>j&1)

def report(n,K):
    need(type(n) is int and type(K) is int and 0<=K<(1<<n)-1,'K must leave visible input(s)')
    q=K.bit_count();s=n-q
    return dict(deleted=q,remaining=s,tests=(1<<q)*(1+s+comb(s,2)),width=q+min(2,s))

def scopes(n,K):
    info=report(n,K)
    for s in masks(info['remaining'],2):
        z=expand(s,((1<<n)-1)^K)
        for t in powers(K):yield t|z

def from_weights(n,K,v):
    a=list(v)
    need(len(a)==1<<n,'wrong count vector size')
    for i in range(n):
        for j in range(1<<n):
            if not j>>i&1:a[j]+=a[j|1<<i]
    return {s:a[s] for s in scopes(n,K)}

def table(n,K,obs):
    U=(1<<n)-1;R=U^K;s=n-K.bit_count()
    t={a:obs[a] for a in scopes(n,K)}
    need(all(type(v) is int and v>=1 for v in t.values()),'inexact moments')
    # Require X cap K = A rather than merely containing A.
    for i in bits(K):
        for x in t:
            if not x&i:t[x]-=t[x|i]
    need(all(v>0 for v in t.values()),'inconsistent slices')
    v=list(bits(R))
    return {a:dict(n=s,total=t[a],one=[t[a|i]for i in v],
              pairs=[[i,j,t[a|v[i]|v[j]]]for i,j in combinations(range(s),2)])
             for a in powers(K)}

def solve(n,m,K,obs,detail=False):
    """Promised family. For K=empty no assumption on incidence. For K larger
    recognize only whether the projected incidence is a forest. All inversions
    use integer subtractions, with exact rational probabilities inside a slice.
    """
    stats=report(n,K)
    need(type(m) is int and 1<=m<=20000,'number of returns')
    V=table(n,K,obs)
    result=dict(n=n,m=m,K=K,**stats)
    trial=base_recover(dict(V[0],empty=1<<m))
    if not trial['forest']:return dict(**result,forest=False,certificate=trial)
    # Projection forest implies all restrictions obtained by deleting rows are forests.
    R=((1<<n)-1)^K
    solutions={0:trial}
    for a,w in V.items():
        if not a:continue
        B,_,both=skeleton(w)
        L,H,_=lower_upper(w,B,both)
        z=L*w['total']
        need(z.denominator==1,'full slice not integral')
        count_log(z.numerator)
        if w['total']*H==1:
            # The slice need not contain a single optional return.
            need(w['total']==1<<w['n'] and z==1 and
                 all(t*2==w['total'] for t in w['one']) and
                 all(t*4==w['total'] for _,_,t in w['pairs']),'inconsistent free slice')
            solutions[a]=dict(late=[],forest=True)
        else:
            u=base_recover(dict(w,full=z.numerator))
            need(u['forest'],'restriction must be a forest')
            solutions[a]=u
    g={K^a:Counter(expand(x,R) for x in t['late']) for a,t in solutions.items()}
    for i in bits(K):
        for b in g:
            if b&i:g[b].subtract(g[b^i])
    need(all(v>=0 for c in g.values() for v in c.values()),'negative multiplicity')
    rows=sorted(b|x for b,c in g.items() for x,v in c.items()for _ in range(v))
    need(len(rows)==m,'wrong row total')
    for a,t in solutions.items():
        need(sorted(pack(x,R)for x in rows if not x&a)==t['late'],'failed restriction replay')
    if detail:result['slices']={s:t['late'] for s,t in solutions.items()}
    return dict(**result,forest=True,late=rows,price=price(n,rows))

def search(n,m,limit,read):
    """Try masks in increasing size, lazily caching aggregate counts.
    Failed masks only require the zero slice (the same oracle scope).
    """
    need(0<=limit<n,'mask search limit')
    data={}
    def look(s):
        if s not in data:data[s]=read(s)
        return data[s]
    tested=0
    for k in masks(n,limit):
        tested+=1
        v=solve(n,m,k,{s:look(s) for s in scopes(n,k)})
        if v['forest']:break
    return dict(**v,candidates=tested,distinct_tests=len(data))

def demo(n,rows,cap):
    obs=from_weights(n,(1<<n)-2,weights(n,rows))
    return search(n,len(rows),cap,obs.__getitem__)
