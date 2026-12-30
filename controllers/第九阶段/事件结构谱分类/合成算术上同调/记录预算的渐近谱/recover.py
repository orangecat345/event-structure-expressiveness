"""Recover the weighted set of normalized pure cost curves using only
a price callback (context factors, integer width) -> positive integer.
"""
from collections import Counter
from fractions import Fraction as Q
from math import prod
from context import build,need,tables,price,X,Y,groups
import argparse,json

def histogram(x):
    widths,m=tables(x)
    out=Counter()
    for row,z in m.items():
        out[tuple(Q(row[0],v)for v in row[1:])]+=z*row[0]
    return widths,out

def identify(read):
    calls=0;memo={}
    def sample(u,w):
        nonlocal calls
        key=(u,w)
        if key not in memo:
            val=read(u,w)
            need(type(val)is int and val>0,'nonempty task charge required')
            memo[key]=val;calls+=1
        return memo[key]
    B=sample((),1);widths=[1]
    def first(lo,hi,yes):
        need(not yes(lo) and yes(hi),'bad binary bracket')
        while hi>lo+1:
            mid=(lo+hi)//2
            if yes(mid):hi=mid
            else:lo=mid
        return hi
    while sample((),widths[-1])>sample((),B):
        last=widths[-1];fee=sample((),last)
        widths.append(first(last,B,lambda v:sample((),v)<fee))
    standalone=calls
    unit=4*B*B
    eps=Q(1,2*unit*B*B)
    top=unit*B+1
    n=len(widths)-1
    def evaluate(f):
        u,w,scale=build(widths,f)
        return sample(u,w)/scale
    def weight(box):
        t=tuple(Q(i,unit)for i in box)
        value=(evaluate((1+eps,)+t)-evaluate((Q(1),)+t))/eps
        need(value.denominator==1 and 0<=value<=B,'measurement contract')
        return int(value)
    seen=Counter()
    def residual(box):
        if 0 in box:return 0
        known=sum(v for x,v in seen.items()if all(r*unit<h for r,h in zip(x,box)))
        return weight(box)-known
    while sum(seen.values())<B:
        limits=[top]*n;key=[]
        for j in range(n):
            def present(t):
                limits[j]=t
                return residual(limits)>0
            k=first(0,top,present)
            limits[j]=k
            value=Q(2*k-1,2*unit).limit_denominator(B)
            need(k-1<=value*unit<k,'rational reconstruction failed')
            key.append(value)
        amount=residual(limits)
        need(amount>0 and not seen[tuple(key)],'no progress')
        seen[tuple(key)]=amount
    need(sum(seen.values())==B,'total mass')
    return widths,seen,dict(standalone=standalone,paired_tests=(calls-standalone)//2,total=calls)

def audit(x):
    w,expected=histogram(x)
    widths,actual,stats=identify(lambda u,v:price(x,u,v))
    need(w==widths and actual==expected,'inversion mismatch')
    return dict(widths=w,profiles=[dict(ratios=list(map(str,t)),mass=c)for t,c in sorted(actual.items())],
                queries=stats)

def spectral_measure(x,beta_key):
    """An exact equality key if the callable correctly identifies equal slopes.
    It is the caller's responsibility to supply such a key, not a float."""
    h=Counter()
    for a,z in groups(x).items():
        values={}
        for k,p in a:
            key=beta_key(k,p)
            values[key]=values.get(key,1)*p
        h[frozenset(values.items())]+=prod(p+1 for k,p in a)*z
    return h

def base2(k,p):
    need(p>=2 and p&(p-1)==0,'power of two required')
    return Q(k+p+1,p+1), p.bit_length()-1

def common_base_measure(x,L):
    need(type(L)is int and L>0,'use the same positive common multiple for both tasks')
    def key(k,p):
        q,r=base2(k,p)
        need(L%r==0,'L must be divisible by the exponent of every order')
        return q**(L//r)
    return spectral_measure(x,key)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--task',type=json.loads,help='JSON array of tagged branches')
    ns=cli.parse_args()
    print(json.dumps(audit(ns.task)if ns.task is not None else dict(X=audit(X),Y=audit(Y)),indent=2))
