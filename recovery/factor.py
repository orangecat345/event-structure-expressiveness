"""Check the local factor bound and its equality clause on small root relations."""
from itertools import product, combinations_with_replacement
from functools import lru_cache
from decimal import Decimal, localcontext
from fractions import Fraction as F
from experiment import XWORDS, next_word


def symmetric():
    actions=dict(a=[0,0,0,4,2],b=[2,3,4,3,4],c=[2,3,2,3,3],d=[2,3,2,3,3])
    answers={}
    S=[set(),set()]
    for h in XWORDS+['cba']:
        images=[]
        for r in range(2):
            q=r
            for e in h:q=actions[e][q]
            images.append(q)
            S[r].add(q)
            for e in set('abcd')-set(h):
                view={'a':'abcd','b':'abcd','c':'','d':'a'}[e]
                key=q,e,frozenset(h).intersection(view)
                assert answers.setdefault(key,next_word('X',h,e) is not None)==(next_word('X',h,e) is not None)
        assert len(set(images))==2
        if h=='cab':f=images
        if h=='cba':assert images==f
    assert S==[{0,2,4},{1,3,4}]
    print('symmetric X pair: two three-code supports, one common code')


@lru_cache(None)
def power(m,k):
    """Rational bracket for k^eta. Endpoints at powers of two are exact."""
    if not k:return F(0),F(0)
    b=F(2*m+1,m+1)
    if k&(k-1)==0:
        val=b**(k.bit_length()-1)
        return val,val
    # Choose nearby dyadic exponents numerically, then prove the bracket
    # by integer powering. Monotonicity is all that is used downstream.
    d=1024
    with localcontext() as ctx:
        ctx.prec=50
        a=int(d*(Decimal(b.numerator)/b.denominator).ln()/Decimal(2).ln())
        v=int((Decimal(k)**(Decimal(a)/d))*10**6)
        w=1+int((Decimal(k)**(Decimal(a+1)/d))*10**6)
    assert 2**a<b**d<2**(a+1)
    lo,hi=F(v,10**6),F(w,10**6)
    assert lo**d<=k**a and hi**d>=k**(a+1)
    return lo,hi


def capacity():
    count=0
    for m in (2,3):
        for L in range(1,8):
            for r in range(1,5):
                for d in combinations_with_replacement(range(1,L+1),r):
                    if sum(d)<L:continue
                    if d in ((L,),(L,L)):continue
                    left=power(m,L)[0]+m*sum(power(m,i)[0] for i in d)
                    right=(m+1)*power(m,sum(d))[1]
                    assert left>right,(m,L,d,float(left-right))
                    count+=1
    print('capacity strict rational checks',count)


def relations(m,n):
    """Binary local roots. Every anchor except epsilon may collapse both roots.
    Retain just the anchor codes and one common outside symbol at each site.
    These incidence patterns include relaxations that need not be controllers.
    """
    roots=list(product(range(2),repeat=n))
    patterns=[(1,)+x for x in product((0,1),repeat=m-1)]
    total=tight=0
    hi=[power(m,v)[1] for v in range(len(roots)+1)]
    for flags in product(patterns,repeat=n):
        # tag m = outside. Distinct tag patterns have disjoint images.
        masks=[]
        for pattern in product(range(m+1),repeat=n):
            mask=sum((1<<(n-1-i)) for i,a in enumerate(pattern) if a<m and flags[i][a])
            masks.append((mask,m not in pattern))
        for bits in range(1,1<<len(roots)):
            R=[i for i in range(len(roots)) if bits>>i&1]
            sizes=[len({x&mask for x in R}) for mask in range(1<<n)]
            K=sum(sizes[mask] for mask,_ in masks)
            N=[sizes[mask] for mask,anchor in masks if anchor]
            estimate=F(m+1,m)**n * sum(hi[x] for x in N)
            assert K>=estimate,(m,n,flags,R,K,float(estimate))
            j=sum(sizes[1<<i]==2 for i in range(n))
            rectangle=len(R)==1<<j
            equality=rectangle and len(R)==min(N)
            if equality:assert K==(m+1)**(n-j)*(2*m+1)**j
            else:assert K>hi[min(N)]*(m+1)**n
            total+=1
            tight+=equality
    print('binary incidence model, m',m,'n',n,'relations',total,'tight',tight)


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    symmetric()
    capacity()
    for m in (2,3):relations(m,3)


if __name__=='__main__':verify()
