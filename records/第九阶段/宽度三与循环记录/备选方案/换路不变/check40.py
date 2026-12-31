"""No numerical optimizer is used in this check. Price every orbit,
solve 17 selected orders exactly, and verify a list against every order.
"""
from swaps import *
from math import comb
from functools import lru_cache
from collections import Counter
from spectrum import mprice
inc=list(combinations(range(4),2))
hard=(
 (6,6,8,8,6,6),(6,7,7,7,7,6),(6,8,6,6,8,6),
 (7,6,7,7,6,7),(7,7,6,6,7,7),(8,6,6,6,6,8),
 (6,6,6,7,7,8),(6,6,6,8,7,7),(6,6,7,9,6,6),
 (6,6,8,7,7,6),(6,7,6,6,9,6),(6,7,7,7,6,7),
 (6,8,7,6,6,7),(7,6,6,6,8,7),(7,6,7,6,7,7),
 (7,7,6,7,7,6),(7,7,7,6,6,7))
def types(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield a,b,c,n-a-b-c
def fit(row,c):
    return all(sum(c[i]for i in range(4)if s>>i&1)>=sum(row[j]for j,(u,v)in enumerate(inc)
               if s>>u&1 and s>>v&1)for s in range(1,16))
def lower(order=hard):
    # For each subset of the selected orders retain its cheapest profile.
    need(all(sum(v)==40 and min(v)>=0 for v in order))
    best={}
    for a in types(40):
        fee=mprice(a)
        hit=sum(1<<i for i,d in enumerate(order)if fit(d,a))
        if hit:best[hit]=min(best.get(hit,(fee,a)),(fee,a))
    # Keep the actual witness too. Ranges with infinite cost cannot
    # accidentally close an infeasible branch.
    entries=sorted((price,m,a)for m,(price,a)in best.items())
    alive=[]
    for v,m,a in entries:
        if not any(m&x==m for _,x,_ in alive):alive.append((v,m,a))
    choices=[[e for e in alive if e[1]>>i&1]for i in range(len(order))]
    @lru_cache(None)
    def rec(s):
        if not s:return (0,())
        i=min(select(s),key=lambda j:len(choices[j]))
        high=None
        for fee,m,a in choices[i]:
            if high is not None and fee>=high[0]:break
            r,z=rec(s&~m)
            trial=(fee+r,(a,)+z)
            if high is None or trial<high:high=trial
        need(high is not None)
        return high
    low,wit=rec((1<<len(order))-1)
    need(sum(mprice(x)for x in wit)==low and all(any(fit(q,c)for c in wit)for q in order))
    need(low>(1<<54))
    drops=[]
    for i in range(len(order)):
        left=((1<<len(order))-1)^(1<<i)
        cost,cert=rec(left)
        need(cost==sum(mprice(x)for x in cert) and cost<=1<<54)
        need(all(any(fit(order[j],c)for c in cert)for j in select(left)))
        drops.append((cost,cert))
    return dict(demands=order,orbits=comb(43,3),patterns=len(entries),active=len(alive),
                calls=rec.cache_info().misses,minimum=low,witness=wit,drop=drops)
def data():
    return [tuple(map(int,x.split()))for x in (E/'short40.txt').read_bytes().splitlines()]
def upper(lib):
    need(len(set(lib))==len(lib)and all(len(a)==4 and min(a)>=0 and sum(a)==40 for a in lib))
    q=[ [sum(1<<i for i,c in enumerate(lib)if c[j]<=u)for u in range(41)]for j in range(4)]
    x=[ [sum(1<<i for i,c in enumerate(lib)if c[j]+c[k]>=u)for u in range(41)]for j,k in inc]
    # The order (a,b,c,d,e,f) here is 01 02 03 12 13 23.
    hist=Counter();one=[0]*len(lib);count=0
    for a in range(41):
        for b in range(41-a):
            ab=x[0][a]&x[1][b]
            for c in range(41-a-b):
                abc=ab&x[2][c]&q[0][a+b+c]
                for d in range(41-a-b-c):
                    before=abc&x[3][d]
                    for e in range(41-a-b-c-d):
                        f=40-a-b-c-d-e
                        accepted=(before&x[4][e]&x[5][f]&q[1][a+d+e]&q[2][b+d+f]&q[3][c+e+f])
                        if not accepted:raise ValueError('missed',(a,b,c,d,e,f))
                        g=accepted.bit_count()
                        if g==1:one[accepted.bit_length()-1]+=1
                        hist[g]+=1;count+=1
    need(count==comb(45,5))
    return dict(types=len(lib),count=count,price=sum(mprice(a)for a in lib),minimum=min(hist),
               essential=sum(bool(z)for z in one),hist=sorted(hist.items()),private=one)
def ordinary():
    # Exhaust all small demands and verify the 10 conditions using the
    # actual choices at each occurrence.
    total=0
    for n in range(1,6):
        for t in combinations_with_replacement(range(6),n):
            h=tuple(t.count(j)for j in range(6))
            seen={tuple(u.count(i) for i in range(4))for u in product(*(inc[j]for j in t))}
            for c in types(n):
                need(fit(h,c)==(c in seen))
                total+=1
    return total
def test():
    a=lower();b=upper(data())
    need(2**54<a['minimum']==19590748675898400<34543415518614110==b['price']<=2**55)
    need(b['types']==b['essential']==112)
    return dict(lower=a,upper=b,cross=ordinary())
if __name__=='__main__':
    v=test()
    print({k:x for k,x in v['lower'].items()if k!='drop'});print({k:x for k,x in v['upper'].items()if k not in ('hist','private')},v['cross'])
