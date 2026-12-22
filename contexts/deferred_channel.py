"""Two binary tests of the order record under a near-minimal budget.

Floating-point evaluations of explicit inequalities are illustrative.
The finite channel check enumerates arbitrary compressed prefix maps and
all admissible response maps at three independent hidden bits.
"""
from itertools import product
from math import log2,log,exp,expm1,log1p
from collections import defaultdict


def entropy(u):
    if not 0<u<1:return 0.
    return -u*log2(u)-(1-u)*log2(1-u)


def channel(theta,u,v):
    return entropy((1-theta)*u+theta*v)-(1-theta)*entropy(u)-theta*entropy(v)


def weight(delta):
    return -(1-delta)*log2(1-delta)


def cost(theta,u,v,delta):
    return (1-theta)*weight(delta)*u+theta*(1-entropy(v))


def split(x,price,delta):
    assert price>0 and 0<=x<=.5
    L=price*(1-delta)
    p=L/(1+L)
    left=-L*log1p(x*expm1(-weight(delta)*log(2)/L))/log(2)
    # 1 - (1+L) log2(x**p+(1-x)**p)
    right=1-(1+L)*log2(x**p+(1-x)**p)
    return left,right


def crossing(price,delta):
    lo,hi=0.,.5
    for _ in range(76):
        mid=(lo+hi)/2
        a,b=split(mid,price,delta)
        if a<b:lo=mid
        else:hi=mid
    x=(lo+hi)/2
    L=price*(1-delta)
    p=L/(1+L)
    u=x*(1-delta)**(1/price)/(1-x+x*(1-delta)**(1/price))
    v=x**p/(x**p+(1-x)**p)
    theta=(x-u)/(v-u)
    a,b=split(x,price,delta)
    assert 0<=u<x<v<.5 and abs(a-b)<1e-10
    val=cost(theta,u,v,delta)+L*channel(theta,u,v)
    assert abs(val-a)<1e-10
    return val,theta,u,v


def rate(price,delta=None):
    if delta is None:
        return max((crossing(price,a/1000)[0],a/1000) for a in range(1,1000))
    return crossing(price,delta)[0]


def curve(excess,beta):
    return max((value-excess/beta)*beta/lam for lam,value in GRID)


def check_compression():
    # Two left flags (one means the alternate row) and one right target.
    # In a class with a free left flag, *every* output carrying that
    # flag's coordinate must be correct. Possible errors require a fixed zero.
    pts=list(product((0,1),repeat=3))
    tested=0
    for mask in range(1<<len(pts)):
        cells=defaultdict(list)
        for i,v in enumerate(pts):cells[mask>>i&1].append(v)
        H=entropy(len(cells[0])/8)
        pins=sum(len(cell)*sum(not any(v[j] for v in cell) for j in range(2))
                 for cell in cells.values())/8
        for replies in range(4):
            wrong=sum(((replies>>q)&1)!=v[2] for q in cells for v in cells[q])/8
            assert pins+1-entropy(wrong)<=H+1e-12
            tested+=1
    return tested


GRID=[(2**(i/4),max(crossing(2**(i/4),d/40)[0] for d in range(1,40)))
      for i in range(-36,17)]


def check():
    print('Deferred channel prefix maps and replies',check_compression())
    for price in (.01,.1,.5,1,2,8,32):
        val,delta=rate(price)
        _,theta,u,v=crossing(price,delta)
        # At the tangent choice the optimum over conditional mismatch
        # probabilities occurs at a common output marginal.
        for i,j in product(range(81),repeat=2):
            a,b=i/80,j/80
            assert cost(theta,a,b,delta)+price*(1-delta)*channel(theta,a,b)>=val-1e-10
        print('Deferred price',price,'delta,theta,bound',
              round(delta,5),round(theta,6),round(val,8))
    for b in (1,.5):
        print('Deferred moments',b,'width at extras .0001/.001/.01/.03',
              [round(curve(s,b),6) for s in (.0001,.001,.01,.03)])
    a=weight(1-exp(-1))
    lo,hi=0.,.5
    for _ in range(58):
        x=(lo+hi)/2
        if x*a+entropy(x)<1:lo=x
        else:hi=x
    print('Deferred strict excess per active fraction',round(lo*a,8))


if __name__=='__main__':check()
