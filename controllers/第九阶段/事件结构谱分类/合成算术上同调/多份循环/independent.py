"""Prices with one independent cyclic or symmetric subgroup per component.
The DP and its input vectors are integral after multiplying by 8 per axis.
"""
import price
from price import need,order
from functools import lru_cache
from fractions import Fraction
import json,argparse

def vectors(ell8):
    need(type(ell8)is int and ell8 in (429,432),'independent multiplier')
    allrows=sorted(set((m,z,max(4*u,ell8))for m,z,u in price.configurations(57,price.B)))
    out=[]
    for x in allrows:
        if not any(all(a<=b for a,b in zip(t,x))for t in out):out.append(x)
    return out

def key(x):
    m,z,u=x
    return Fraction(8*z-u,8*m-u)
def step(x,w):
    m,z,u=x
    t,l=w
    return 8*z*t+8*(m-z)*l,u*l
def repeated(x,q):
    m,z,u=x
    return u**q+(8*m-u)*sum((8*z)**i*u**(q-1-i)for i in range(q))

@lru_cache(None)
def table(q,ell8):
    rows=vectors(ell8)
    D=[[(1,1)]]+[[]for i in range(q)]
    for x in sorted(rows,key=key):
        for i in range(1,q+1):
            D[i]=price.frontier(D[i]+[step(x,w)for w in D[i-1]])
    V=[min(repeated(x,i)for x in rows)for i in range(q+1)]
    need([v[0][0]for v in D]==V,'mixed price expected to equal homogeneous minimum')
    return V

def estimate(n,all_perms=False):
    need(type(n)is int and 1<=n<=512,'copies')
    a=432 if all_perms else 429
    d=min(n,32)
    D=table(32,a)
    lb=1
    for i in range(1,d+1):
        val=min(D[j]*(8*57)**(i-j)for j in range(i+1))
        lb=max((val+8**i-1)//8**i,(a*lb+7)//8)
    for i in range(d,n):lb=(a*lb+7)//8
    high=57**n
    need(lb<=high,'price')
    sharp=n==d and all(D[j]>(8*57)**j for j in range(1,n+1))
    return dict(copies=n,group='S3'if all_perms else'C3',low=lb,high=high,
        exact=lb==high,product_forced=True if sharp else None,
        bits=[(v-1).bit_length()for v in (lb,high)])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('copies',type=int,nargs='?',default=6)
    n=cli.parse_args().copies
    print(json.dumps([estimate(n),estimate(n,True)],indent=2))
