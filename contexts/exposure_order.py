"""Local suffix comparisons and finite instantiations of the order bound."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2
from exposure import Expose,G,X,Y,C,R,P,S,H,support
from prime_grouped import dag


def steps(B,L,F,path):
    keys=[]
    for e in path:
        assert e in L[F]
        keys.append((e,B.views(e,F)[1]))
        F=F|{e}
    return F,tuple(keys)


def orientation(B,L,left,c,x,y,j,k):
    # c=1 leads to BOTH local choices, regardless of which goes first.
    a=(G[0],)+((C[0],) if c else ())+tuple(X(i) for i in sorted(x))
    b=(G[1],)+((C[1],) if c else ())+tuple(Y(i) for i in sorted(y))
    pick=((S(j),) if j else ())+(R(k),)
    first,second=(a,b) if left else (b,a)
    anchor,_=steps(B,L,frozenset(),first)
    h=H[0 if left else 1]
    assert B.views(h,anchor)[0]==frozenset(first[:1])
    assert (h in L[anchor])==(not c)
    F,keys=steps(B,L,anchor,second[:1]+pick+second[1:])
    assert P(k) not in F
    return F,keys,B.views(P(k),F)[0],P(k) in L[F]


def check_suffix(d):
    B=Expose(d,d,True)
    L,_=dag(B)
    zero=Counter()
    by_final=Counter()
    masks=[support(i,d) for i in range(1<<d)]
    for j,k,c in product(range(d),range(d),range(2)):
        for x,y in product(masks,repeat=2):
            if j in x or k not in y:continue
            # Both orientations have exactly the same final configuration.
            left,keys1,view,ok=orientation(B,L,True,c,x,y,j,k)
            right,keys2,view2,ok2=orientation(B,L,False,c,x,y,j,k)
            assert left==right and not ok and not ok2 and view==view2==(True,True)
            # The common projected readout is evaluated at (True,False).
            for z in masks:
                F,U,W,yes=orientation(B,L,True,c,z,y,j,k)
                assert U==keys1
                if j in z:assert W==(True,False) and not yes
                F,U,W,yes=orientation(B,L,False,c,x,z,j,k)
                assert U==keys2
                if k not in z:assert W==(True,False) and yes
                zero[c]+=2
            by_final[left]+=1
    assert sum(zero.values())==d*d*(1<<(3*d))
    print('Order suffixes',d,'same configurations',len(by_final),
          'checks by choice',sorted(zero.items()))


def postimages():
    # For each left mask b and bit j in it, verify the order of inserting
    # the selectors before and after the opposite signals. The latter
    # insertion has a common write key when the original mask missed j.
    for variant in (False,True):
        B=Expose(3,3,variant)
        L,_=dag(B)
        checks=0
        masks=[support(i,3) for i in range(8)]
        for j,k,c in product(range(3),range(3),range(2)):
            pick=((S(j),) if j else ())+(R(k),)
            def before(x):
                return frozenset([G[0]]+([C[0]] if c else [])+[X(i) for i in x])
            def suffix(y):
                return (G[1],)+pick+tuple(Y(i) for i in sorted(y))
            h={}
            for y in masks:
                commands=set()
                for x in masks:
                    pre=before(x)
                    F,keys=steps(B,L,pre,suffix(y))
                    commands.add(keys)
                    G0,_=steps(B,L,pre,(G[1],)+tuple(Y(i) for i in sorted(y)))
                    G1,late=steps(B,L,G0,pick)
                    assert G1==F
                    if j not in x:assert h.setdefault('late',late)==late
                    else:
                        probe,_=steps(B,L,F,sorted(B.x-F) if not variant else ())
                        view=B.views(P(k),probe)[0]
                        assert h.setdefault(('view',x),view)==view
                        assert (P(k) in L[probe])==(k not in y)
                    checks+=1
                assert len(commands)==1
        print('Common postimage experiment',int(variant),'interchanges',checks)


def entropy(d,s,delta):
    # The tabulated numerical values illustrate the analytic inequality.
    # The multi-start ratios below are exact rational numbers.
    ell=-log2(1-delta)
    u=min(.5,s/(d*ell))
    h=0 if not u else -u*log2(u)-(1-u)*log2(1-u)
    return max(0.,1-delta-h)


def rates():
    for d in (1,4,16,64,256,1024):
        print('Order bound d',d,'width bits at extras 0.01/0.1/1',
              [round(max(entropy(d,s,j/1000) for j in range(1,1000)),6)
               for s in (.01,.1,1)])
    for p in (2,4,16,64,256):
        b=p+2*((p-1).bit_length())
        ratio=Fraction(1<<b,(1<<b)+p*(1<<p))
        assert ratio>=Fraction(p,p+1)
        print('Exposure lower ratio',p,b,ratio)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for d in (1,2,3):check_suffix(d)
    postimages()
    rates()


if __name__=='__main__':check()
