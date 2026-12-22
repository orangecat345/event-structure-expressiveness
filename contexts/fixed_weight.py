"""Exact combinatorial checks for the equal-weight order sampling scheme.

Betting on the last bit from an unobserved continuation does not require
the actual configuration to be a forced one. We check those continuations
by changing only the prepared signals. Prices are numerical illustrations.
"""
from itertools import combinations,product
from math import comb,log,log2,log1p
from fractions import Fraction
import address as ad
from local_probes import Local,head,pr
from exposure import X,Y,G,H,C,S,R,P
from anchors import Phased


class Both(Phased):
    def views(self,e,F,opened=frozenset(),tap=frozenset()):
        gv,uv=super().views(e,F,opened,tap)
        if e in G:uv=G[1-e[1]] in F
        return gv,uv


def run(B,F,trace):
    keys=[]
    for e in trace:
        assert e in B.ready(F)
        keys.append((e,B.views(e,F)[1]))
        F=F|{e}
    return F,tuple(keys)


def address(B,left,c,x,y,j,k):
    gate=ad.pg.g(0)
    pick=ad.pg.x(0,0)
    a=[ad.X(h) for h in sorted(x)]
    b=[ad.Y(h,1) for h in sorted(y)]
    first,second=(a,b) if left else (b,a)
    u=[gate]+([pick] if c else [])+first
    F,_=run(B,frozenset(),u)
    assert B.views(head(0),F)[0]==(frozenset({gate}),False)
    assert (head(0) in B.ready(F))== (not c)
    select=B.digits_for(ad.X(j),ad.Y(k,1))
    final,keys=run(B,F,select+(ad.R,)+tuple(second))
    probe=ad.Y(k,2)
    assert probe not in final
    return final,keys,B.views(probe,final)[0],probe in B.ready(final)


def early(B,left,c,x,y,j,k):
    a=[G[0]]+([C[0]] if c else [])+[X(h) for h in sorted(x)]
    b=[G[1]]+([C[1]] if c else [])+[Y(h) for h in sorted(y)]
    first,second=(a,b) if left else (b,a)
    F,_=run(B,frozenset(),first)
    test=H[int(not left)]
    assert B.views(test,F)[0]==frozenset(first[:1])
    assert (test in B.ready(F))==(not c)
    select=([S(j)] if j else [])+[R(k)]
    final,keys=run(B,F,second[:1]+select+second[1:])
    assert P(k) not in final
    return final,keys,B.views(P(k),final)[0],P(k) not in B.ready(final)


def samples(d,B,build):
    universe=frozenset(range(d))
    queries=checks=0
    for a in range(1,d):
        subs=list(map(frozenset,combinations(universe,a)))
        for c,L,T in product(range(2),subs,subs):
            x,y=universe-L,T
            for j,k in product(L,T):
                F,kl,vl,_=build(B,True,c,x,y,j,k)
                H,kr,vr,_=build(B,False,c,x,y,j,k)
                assert F==H and vl==vr==(True,True)
                queries+=1
                for z in subs:
                    _,u,v,g=build(B,True,c,universe-z,y,j,k)
                    assert u==kl
                    if j not in z:assert v==(True,False) and g
                    _,u,v,g=build(B,False,c,x,z,j,k)
                    assert u==kr
                    if k not in z:assert v==(True,False) and not g
                    checks+=2
    return queries,checks


def cap(d):
    return max((a*log2(d/a),a) for a in range(1,d))


def record(d,s):
    D,_=cap(d)
    p=min(.5,s/D)
    if not p:return 1.
    return 1+p*log2(p)+(1-p)*log2(1-p)


def gap(d,price):
    D,_=cap(d)
    if not price:return 0.
    return price*log1p(2**(-D/price))/log(2)


def check():
    projections=0
    for d in range(2,49):
        for a in range(1,d):
            for r in range(a+1):
                assert Fraction(comb(d-r,a-r),comb(d,a))<=Fraction(a,d)**r
                projections+=1
    print('Fixed weight intersections, exact fractions',projections)
    inner=Local(pr.Projection(2,2,{(0,1):(0,1)}))
    for d in range(2,5):
        A=ad.Address(d,(2,)*d,inner)
        B=Both(d,d,True)
        u=samples(d,A,address)
        v=samples(d,B,early)
        assert u==v
        print('Fixed weight d',d,'configurations/substitutions per interface',u)
    for d in (2,4,8,16,64,256):
        D,a=cap(d)
        for lam in (.125,.5,1,2,4,16):
            p=1/(1+2**(D/lam)) if D/lam<1000 else 0
            optimum=p*D+lam*record(d,p*D)
            assert abs(optimum-(lam-gap(d,lam)))<1e-10
            for i in range(501):
                s=i*D/1000
                assert s+lam*record(d,s)>=optimum-1e-10
        print('Fixed weight d,a',d,a,'record bits for 0.01/0.1/1 extra bits',
              [round(record(d,s),6) for s in (.01,.1,1)],
              'gap at price 1',format(gap(d,1),'.6g'))


if __name__=='__main__':check()
