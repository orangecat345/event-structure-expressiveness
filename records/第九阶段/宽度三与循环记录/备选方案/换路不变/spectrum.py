"""Prices under exchangeability. Exact integer calculations and finite
checks. Entropy comparisons use products of integer powers, no floating
approximations in tests.
"""
from swaps import *
from fractions import Fraction as Q
from math import comb, log2
from collections import Counter
from functools import lru_cache
def options(q=4,k=2,b=1):
    cols=list(product(range(q),repeat=b))
    orders=list(product(tuple(combinations(range(q),k)),repeat=b))
    masks=[sum(1<<j for j,s in enumerate(orders)if all(i in edge for i,edge in zip(x,s)))for x in cols]
    return cols,orders,masks
def orientation(q,k,b):
    cols,orders,masks=options(q,k,b)
    # At a fixed ordering every demand takes its first compatible option.
    # Minimize entropy by maximizing the numerator prod a_i ^ a_i.
    @lru_cache(None)
    def solve(remaining):
        if not remaining:return 1,()
        best=(0,())
        for i,m in enumerate(masks):
            g=(m&remaining).bit_count()
            if not g:continue
            win,seq=solve(remaining&~m)
            r=g**g*win
            if r>best[0]:best=r,((i,g),)+seq
        return best
    n=len(orders)
    high,answer=solve((1<<n)-1)
    assert sum(d for _,d in answer)==n
    v=Q(n**n,high)
    return dict(size=b,cells=len(cols),orders=n,distinct=solve.cache_info().misses,
                priority=[cols[i]for i,d in answer],groups=[d for i,d in answer],
                ratio=[v.numerator,v.denominator],root=n)
def direct(q,k,b):
    c,y,m=options(q,k,b)
    # Independent bottom-up check on all subsets of the column set.
    slopes=[1]
    covered=[0]
    full=(1<<len(y))-1
    for s in range(1,1<<len(c)):
        high=0;t=0
        for j in select(s):
            u=s^(1<<j)
            fresh=(m[j]&~covered[u]).bit_count()
            high=max(high,slopes[u]*fresh**fresh)
            t=m[j]|covered[u]
        slopes.append(high);covered.append(t)
    need(covered[-1]==full)
    return Q(len(y)**len(y),slopes[-1])
def exact_uniform():
    out=[]
    for b in (1,2):
        data=orientation(4,2,b)
        v=Q(*data['ratio'])
        need(direct(4,2,b)==v)
        if b==1:need(v==432 and data['groups']==[3,2,1])
        else:
            need(4**36<v<7**36 and v<432**12)
        out.append(data)
    return out
def mprice(s):
    return factorial(sum(s))//prod(factorial(t)for t in s)
def threshold(n):
    a=(n+1)//2;c=n//6
    return a,n-a-c,c,0
def balanced(n):
    k,r=divmod(n,6)
    # 01,23,02,13,03,12 adds matchings one by one.
    order=(0,5,1,4,2,3)
    return tuple(k+int(i in order[:r]) for i in range(6))
def by_priority(h,rule):
    a=[0]*4
    for w,pair in zip(h,pairs):
        v=next(i for i in rule if str(i)in pair)
        a[v]+=w
    return tuple(sorted(a,reverse=True))
def simple(n):
    a,b,c,_=threshold(n)
    m=mprice((a,b,c))
    library=set()
    for i in range(a,n+1):
        for j in range(min((n-i)//2,c)+1):
            library.update(permutations((i,n-i-j,j,0)))
    u=sum(map(mprice,library))
    need(m<=u<=144*m)
    if n>1:need(3*b<=2*(a+1)and 2*c<=b)
    return dict(n=n,hist=[a,b,c],worst=m,constructed=u,bits=[(m-1).bit_length(),(u-1).bit_length()])
def try_all(top):
    info=[]
    rules=tuple(permutations(range(4)))
    for n in range(1,top+1):
        demand=balanced(n);v=threshold(n)
        need(min(mprice(by_priority(demand,r))for r in rules)==mprice(v))
        if n<=9:
            cases=0;peak=0
            for t in combinations_with_replacement(range(6),n):
                a=tuple(t.count(x)for x in range(6))
                peak=max(peak,min(mprice(by_priority(a,r))for r in rules))
                cases+=1
            need(peak==mprice(v))
            info.append((n,cases,peak))
    return info
def pairswap():
    # Fractional orbit cover when only the two members of each block
    # may be exchanged. Costs of the orbits are 1 or 2 words.
    orbs=list(combinations_with_replacement(letters,2))
    req=list(combinations_with_replacement(pairs,2))
    def hit(v,y):return any(all(x in t for x,t in zip(a,y))for a in permutations(v))
    primal={v:(Q(3,8)if v[0]==v[1]else Q(1,4))for v in orbs}
    dual={y:(Q(1,3)if y[0]==y[1]else Q(5,6)if set(y[0]).isdisjoint(y[1])else 0)for y in req}
    need(all(sum(p for v,p in primal.items()if hit(v,y))>=1 for y in req))
    need(all(sum(p for y,p in dual.items()if hit(v,y))<=multiplicity(v)for v in orbs))
    need(sum(p*multiplicity(v)for v,p in primal.items())==sum(dual.values())==Q(9,2))
    return dict(types=len(orbs),orders=len(req),price=[9,2])
if __name__=='__main__':
    for v in exact_uniform():
        print(v, float(Q(*v['ratio']))**(1/v['root']/v['size']))
    print(simple(40),pairswap())
