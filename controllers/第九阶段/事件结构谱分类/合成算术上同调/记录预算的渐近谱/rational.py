"""Construct two tasks with R=1 and worst price ratio Theta(N**gamma).
The input is a nonnegative fraction. Return compressed weighted branches.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb,ceil,prod
from overhead import counts,profile,M,half,independent,factor,need
import argparse,json

def series(b):return [(-1)**(b-i)*comb(b,i)for i in range(b+1)]
def square(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def laurent(r,a,b):
    A=[2*comb(b,j)for j in range(b+1)]
    B=A[:]
    for i,v in enumerate(series(a)):B[i]+=v
    x=[2*r*t for t in square(A,B)]
    for i,v in enumerate(series(b)):x[i]-=v
    lhs={(j,)+(0,)*r:c for j,c in enumerate(x)}
    rhs={}
    for sign,c in [(1,A),(-1,B)]:
        for i in range(r):
            for j,w in enumerate(square(c,c)):
                rhs[(j,)+tuple(sign*(t==i)for t in range(r))]=w
    need(min(B)>0 and min(lhs.values())>0 and min(rhs.values())>0,'negative coefficient')
    return lhs,rhs

def polynomial(poly,z):
    return sum(t*prod(q**b for b,q in zip(e,z))for e,t in poly.items())

def lift(X,Y):
    trans={z:counts((0,)+z)for z in set(X)|set(Y)}
    base=tuple(1+max(0,-min(a))for a in zip(*trans.values()))
    p=profile(base)
    items={z:tuple(t+i for t,i in zip(base,g))for z,g in trans.items()}
    need(len(set(items.values()))==len(items),'non-injective transformation')
    common=max(map(M,items.values()))
    def task(poly):
        out={}
        for z,c in poly.items():
            g=items[z]
            m=common*c//M(g)
            need(m>0 and M(g)*m==common*c and min(g)>0,'not integral')
            need(profile(g)==(0,)+tuple(t+i for t,i in zip(p[1:],z)),'wrong slope vector')
            out[g]=m
        return out
    return task(X),task(Y)

def certificate(r,a,b):
    X,Y=laurent(r,a,b)
    for z,inp in [(Q(1),[Q(1)]*r),(Q(11,10),[Q(100+i+1,100)for i in range(r)]),
                  (Q(3,2),[Q(1)]*r)]:
        A=2*(1+z)**b;B=A+(z-1)**a
        err=(z-1)**b+sum((A*v-B)**2/v for v in inp)
        arg=[z]+inp
        need(polynomial(Y,arg)-polynomial(X,arg)==err,'sum of squares')
    return lift(X,Y)

def rows(task):
    return [dict(counts=g,tags=c)for g,c in sorted(task.items())]

def construct(gamma,detail=False):
    g=Q(gamma)
    need(g>=0,'negative power')
    if g==0:
        X=Y={():1};d=0;params=None
    elif (2*g).denominator==1:
        d=int(2*g);X,Y=half(d);params=None
    else:
        r=ceil(2*g);t=Q(1,2)-g/r
        a,b=t.numerator,t.denominator
        need(0<2*a<b and r*(Q(1,2)-Q(a,b))==g,'exponents')
        X,Y=certificate(r,a,b)
        d=r+1;params=dict(r=r,a=a,b=b)
    def cols(task):
        v=list(map(profile,task))
        return [tuple(x-t[-1]for x in t[:-1])for t in zip(*v)]
    left=cols(X);right=cols(Y)
    need(independent(right)and len(right)==d+1,'right affine rank')
    if params:
        need(len(set(left))==2 and left[1]!=left[0] and all(t==left[0]for t in left[2:]),
             'left affine rank')
    else:need(len(set(left))==1,'left affine rank')
    need(all(sum(c*M(k)for k,c in task.items())>0 for task in (X,Y)),'empty')
    if params:
        need(sum(c*M(k)for k,c in X.items())==sum(c*M(k)for k,c in Y.items()),'vertex')
    else:
        def power(k,c):return (c*M(k))**(d+1)*2**sum(profile(k))
        x=power(*next(iter(X.items())))
        need(all(x==power(k,c*(d+1))for k,c in Y.items()),'uniform mixture')
    item=dict(gamma=str(g),minimum_kinds=d,parameters=params,
              generators=[factor(i+1)for i in range(d)],distinct_branches=[len(X),len(Y)],
              tag_count_bits=[sum(t.values()).bit_length()for t in (X,Y)],
              max_factors=max(sum(k)for k in set(X)|set(Y)))
    if detail:item.update(X=rows(X),Y=rows(Y))
    return item

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('gamma',nargs='?',default='1/4',type=Q)
    ap.add_argument('--detail',action='store_true',help='include generator multiplicities and tag counts')
    opt=ap.parse_args()
    g=opt.gamma
    if not 0<=g<=10 or (g>0 and (Q(1,2)-g/ceil(2*g)).denominator>240):
        ap.error('demonstration limited to 0..10 and contact order <= 240')
    print(json.dumps(construct(g,opt.detail),indent=2))
