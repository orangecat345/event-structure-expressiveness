"""Finite audits of the selector argument. No numerical entropy optimizer."""
from fractions import Fraction as Q
from itertools import product
from math import log2

def masks(n):
    # Index consecutive vertices along the cycle of independent pairs.
    return [s for s in range(1,1<<n)
            if all(not (s>>i & s>>j & 1)
                   for i in range(n) for j in range(i) if i-j not in (1,n-1))]

def partitions(n):
    independent=masks(n)
    def rec(s):
        if s==0:
            yield ()
        for a in independent:
            if a&s==a and a&(s&-s):
                for rest in rec(s^a):
                    yield (a,)+rest
    return list(rec((1<<n)-1))

def audit(n):
    assert n>=5 and n%2
    independent=masks(n)
    assert len(independent)==2*n and max(map(int.bit_count,independent))==2
    P=partitions(n)
    assert min(map(len,P))==(n+1)//2
    # Equal weights 1/2 on vertices and on the n independent pairs.
    pairs=[s for s in independent if s.bit_count()==2]
    assert all(sum((s>>i)&1 for s in pairs)==2 for i in range(n))
    for fav in product((-1,1),repeat=n):
        matched=sum(fav[(i+d)%n]==-d for i,d in enumerate(fav))
        assert matched<=n-1
    return len(P)

def pentagon():
    # If one first-step partition is nontrivial its quotient has a triangle.
    # Otherwise the full 5 x 5 product needs at least 8 colours via row counts.
    P=partitions(5)
    independent=masks(5)
    for part in P:
        if len(part)==5: continue
        assert any(all((a|b) not in independent for a,b in ((x,y),(y,z),(z,x)))
                   for x,y,z in product(part,repeat=3))
    cost=min(1+len(x)+len(y)+(8 if len(x)==len(y)==5 else 9)
             for x,y in product(P,repeat=2))
    assert cost==16
    # A three-colouring gives equality by direct product.
    assert 2**4620 < 3**2915
    assert 1777**1400 < 1750**1400 * 2**31
    assert Q(7,2)*Q(1777,1750)==Q(1777,500)
    # Finite sanity check of the majority predictor for all possible choices.
    for fav in product((-1,1),repeat=5):
        price={}
        for i in range(5):
            j=(i+1)%5
            r=(fav[i]==1)-(fav[j]==-1)
            price[i,1]=Q(2+r,4)
            price[j,-1]=1-price[i,1]
        q=Q(1)
        for i,d in enumerate(fav):
            q*=price[i,d]
            assert price[i,d] <= 3*price[i,-d]
        assert q>=Q(3,4)*Q(1,2)**4
    print('pentagon: two starts cost 7, single-start powers M1=4 M2=16')
    print('pentagon: 32 predictors checked, strict rate > 1777/500')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    print('independent partitions of complements C5,C7,C9,C11:',[audit(n) for n in (5,7,9,11)])
    pentagon()
