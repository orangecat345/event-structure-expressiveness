"""Canonical labellings for four coordinates with four letters per coordinate.
Sort by marginal counts and by the multiset of numbers of private boxes
through the points in each slice. Try all permutations on ties.
"""
from itertools import product,permutations,combinations
from collections import Counter
from functools import lru_cache
from enumerate36 import E,K,H,need,L
import plans
@lru_cache(None)
def orders(x):
    return [p for p in permutations(range(4)) if all(x[i]<=x[j]for i,j in zip(p,p[1:]))]
def counts(m):
    return tuple(tuple(q.bit_count()for q in L.slices(m,d))for d in range(4))
def profile(m):
    return tuple(sorted(tuple(sorted(v))for v in counts(m)))
def code(m):
    return tuple(tuple(v>>2*i&3 for i in range(4))for v in L.bits(m))

@lru_cache(None)
def canonical(m):
    private=Counter((b&m).bit_length()-1 for b in B if (b&m).bit_count()==1)
    t=tuple(tuple((len(q),tuple(sorted(private[i]for i in q))) for s in range(4)
              for q in [[i for i in L.bits(m)if i>>(2*d)&3==s]])for d in range(4))
    a=tuple(tuple(sorted(z))for z in t)
    w=code(m);res=None;ties=0
    for q in orders(a):
        def perm(l,j):
            return tuple(tuple(p.index(i)<<(2*j)for i in range(4))for p in orders(l))
        u=tuple(tuple(row[i]for i in q)for row in w)
        for b,c,d,e in product(*(perm(t[q[j]],j)for j in range(4))):
            g=sum(1<<(b[r]+c[s]+d[h]+e[k])for r,s,h,k in u)
            if res is None or res>g:res=g;ties=0
            if res==g:ties+=1
    need((24**5)%ties==0)
    return res,(24**5)//ties

B=tuple(L.boxes(4))
def minimal(m):
    used=0
    for b in B:
        w=m&b
        need(w)
        if w.bit_count()==1:used|=w
    return used==m
def small(f,n=36):
    opt=canonical(plans.star(4))
    unique={opt[0]:opt[1]};cnt=0;extensions=0
    for line in f.splitlines():
        a=line.split()
        if a[0]!='W':continue
        m=sum(int(u,16)<<(64*i)for i,u in enumerate(a[1:]))
        need(m.bit_count()==n)
        cnt+=1
        if not minimal(m):
            extensions+=1
            continue
        r,g=canonical(m)
        unique[r]=g
    return unique,cnt,extensions
