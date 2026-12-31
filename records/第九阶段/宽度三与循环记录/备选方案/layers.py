"""Exact classification of small three-lane catalogues using two-lane slices."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,permutations,product
from math import factorial
from time import perf_counter

def check(ok, msg='inconsistent finite enumeration'):
    if not ok: raise ValueError(msg)

def bits(m):
    while m:
        x=m&-m
        yield x.bit_length()-1
        m^=x

def indices(ns):
    out=0
    for k in ns: out|=1<<k
    return out

def boxes(n):
    for b in product(combinations(range(4),2),repeat=n):
        yield indices(sum(i*4**j for j,i in enumerate(p)) for p in product(*b))

@lru_cache(None)
def weight(j):
    return tuple(indices(c)for c in combinations(range(16),j))

@lru_cache(None)
def small():
    bs=tuple(boxes(2))
    a=bytearray(all(b&m for b in bs)for m in range(1<<16))
    check(not any(a[v]for k in range(7)for v in weight(k)))
    check([sum(a[v]for v in weight(k))for k in (7,8)]==[96,1512])
    return a

@lru_cache(None)
def group():
    # Row/column permutations, with optional transpose.
    return [tuple(1<<(p[(x//4 if z else x%4)]*4+q[(x%4 if z else x//4)])for x in range(16))
            for p,q in product(permutations(range(4)),repeat=2) for z in (False,True)]

def transform(w,g):
    return sum(g[i] for i in bits(w))

@lru_cache(None)
def map2(w):
    """All plane symmetries taking the given slice to the least integer."""
    t=tuple(bits(w))
    images=[sum(g[i]for i in t)for g in group()]
    z=min(images)
    return z,[g for g,v in zip(group(),images) if v==z]

def canon2(k):
    remaining=set(weight(k))
    while remaining:
        u=min(remaining)
        remaining.difference_update(transform(u,g)for g in group())
        yield u

def by_size(u):
    return u.bit_count(),u

def pack(planes):
    return sum(u<<(16*i)for i,u in enumerate(planes))

def slices(m,d):
    a=[0]*4
    for i in bits(m):
        j=i//4**d%4
        a[j]|=1<<(i%4**d+4**d*(i//4**(d+1)))
    return a

def canon3(m):
    """Choose first axis and its first letter. Normalise its plane. Sort the other planes."""
    candidates=[]
    least=(17,1<<16)
    for d in range(3):
        a=slices(m,d)
        for i,v in enumerate(a):
            if v.bit_count()>least[0]:continue
            b,gs=map2(v)
            key=by_size(b)
            if key<least:
                least=key;candidates.clear()
            if key==least:candidates.append((a[:i]+a[i+1:],gs))
    best=None;stabilizer=0
    for tail,gs in candidates:
        for g in gs:
            v=tuple(sorted((transform(u,g)for u in tail),key=by_size))
            if best is None or v<best:best=v;stabilizer=0
            if v==best:
                # Every tail ordering that gives this list is a different permutation.
                r=1
                for mult in Counter(v).values():r*=factorial(mult)
                stabilizer+=r
    n=24**3*6
    check(n%stabilizer==0)
    return pack((least[1],*best)),n//stabilizer

def normalized(profile):
    a,b,c,d=profile
    ok=small()
    for u in canon2(a):
        mates={k:[v for v in weight(k) if ok[u|v]]for k in {b,c,d}}
        for v in mates[b]:
            if b==a and v<u:continue
            third=[w for w in mates[c]if ok[v|w]and(c!=b or w>=v)]
            if not third:continue
            last=[w for w in mates[d]if ok[v|w]]
            for w in third:
                for x in last:
                    if (d!=c or x>=w)and ok[w|x]:
                        yield pack((u,v,w,x))

def roots(limit=17,show=False):
    check(15<=limit<=17)
    out={};summary={}
    bs=tuple(boxes(3))
    for n in range(15,limit+1):
        t=perf_counter()
        count=Counter()
        for p in combinations_with_replacement(range(1,7),4):
            if sum(p)!=n or p[0]+p[1]<7:continue
            for m in normalized(p):
                r,size=canon3(m)
                count[''.join(map(str,p))]+=1
                if r in out:check(size==out[r])
                else:
                    check(r.bit_count()==n and all(b&r for b in bs))
                    out[r]=size
        nn=[z for u,z in out.items()if u.bit_count()==n]
        summary[str(n)]={'patterns':dict(count),'classes':len(nn),'labelled':sum(nn)}
        if show:print(n,summary[str(n)],round(perf_counter()-t,3),flush=True)
    return dict(sorted(out.items(),key=lambda x:by_size(x[0]))),summary

if __name__=='__main__':
    import sys
    r,c=roots(int(sys.argv[1]) if len(sys.argv)>1 else 17,True)
    if len(sys.argv)>2:
        from pathlib import Path
        Path(sys.argv[2]).write_text(''.join(f'{m:016x} {n}\n'for m,n in r.items()),encoding='ascii')
