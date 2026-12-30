"""Six anonymous returns. Finite optimal start, then an integer extension."""
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache
from basis import masks,need
from five import population,choose,append,solve as small

exceptions={(2,2,3,3,3),(2,3,3,3,4)}

def target(n):
    need(n>=5,'start with at least 5 columns')
    return 16 if n==5 else 6*n-15

def shape(sizes):
    return 3 if 3 in sizes else 2 if 2 in sizes else 4

def grids(a,h):
    X=population(a,[x for x,y in h])
    Y=population(6-a,[y for x,y in h])
    return [tuple([2*x+1 for x in u]+[2*y for y in v])for u in X for v in Y]

def panels():
    for n in (5,6):
        for a in (3,2,4):
            allowed=(2,3,4) if a==3 else (2,4)if a==2 else (4,)
            pairs=[(x,y)for x in range(a+1)for y in range(7-a)if x+y in allowed]
            for h in combinations_with_replacement(pairs,n-1):
                s=tuple(sorted([a]+[x+y for x,y in h]))
                if s not in exceptions:yield n,a,h
    for S in sorted(exceptions):yield 5,0,S

def seed(n,a,h):
    if a:
        W=grids(a,h)
        pts=[t for t in masks(n,3)if (t>>1).bit_count()>=2]
        first=2*n-1
    else:
        W=population(6,h)
        pts=[t for t in masks(n,3)if t.bit_count()>=2]
        first=n
    return W,pts,first

@lru_cache(maxsize=150)
def obtain(n,a,h):
    W,pts,first=seed(n,a,h)
    z,c=choose(W,pts,target(n)-first)
    need(z is not None,'failed decision '+str((n,a,h)))
    return z,c

def initial(n,read):
    if n<=4:return small(n,6,read)
    sizes=[read(1<<i)for i in range(n)]
    p=next((i for i,t in enumerate(sizes) if t in (0,6,1,5)),None)
    def lift(v,S):return sum(1<<i for b,i in enumerate(S) if v>>b&1)
    if p is not None:
        I=[j for j in range(n)if j!=p]
        t=sizes[p]
        if t in (0,6):
            Q=initial(n-1,lambda u:read(lift(u,I)))
            return [lift(u,I)|((1<<p)if t else 0)for u in Q]
        x=[read(1<<j|1<<p)for j in I]
        own=sum(1<<k for k,(j,q)in enumerate(zip(I,x)) if (q if t==1 else sizes[j]-q))
        Q=small(n-1,5,lambda u:read(lift(u,I))-int(u&own==u))
        return [lift(u,I)|((1<<p)if t==5 else 0)for u in Q]+[lift(own,I)|((1<<p)if t==1 else 0)]
    S=tuple(sorted(sizes))
    if S in exceptions:
        I=sorted(range(n),key=sizes.__getitem__)
        z,_=obtain(n,0,S)
    else:
        a=shape(S);p=sizes.index(a)
        xs={i:read(1<<p|1<<i) for i in range(n) if i!=p}
        vals=sorted((x,sizes[i]-x,i)for i,x in xs.items())
        I=[p]+[i for x,y,i in vals]
        z,_=obtain(n,a,tuple((x,y)for x,y,i in vals))
    while type(z)is list:
        v=read(lift(z[0],I))
        need(v in z[1],'unexpected answer')
        z=z[1][v]
    return sorted(lift(u,I)for u in z)

def solve(n,read):
    D=initial(min(n,6),read)
    for j in range(6,n):D=append(D,j,read)
    return sorted(D)

def replay():
    import hashlib,json
    dig=hashlib.sha256()
    counts=Counter()
    dist=Counter()
    cases=nodes=0
    for n,a,h in panels():
        W,pts,used=seed(n,a,h)
        z,c=obtain(n,a,h)
        dig.update(json.dumps([n,a,h,z],separators=(',',':')).encode())
        # Replay the answers directly. The leading-column conditioning is known.
        for v in W:
            f=z;k=used
            while type(f)is list:
                s=f[0]
                need(s in pts,'probe not available')
                f=f[1][sum(t&s==s for t in v)]
                k+=1
            need(f==v and k<=target(n),'wrong leaf')
            dist[k]+=1
        cases+=1;nodes+=c
        counts[f'{n}/{a}']+=len(W)
    return dict(cases=cases,systems=dict(counts),depth=dict(dist),nodes=nodes,sha=dig.hexdigest())
