"""Finite, exact checks for polynomial overhead and moving spectral directions.
Integer breakpoints, all p=2. Branch multiplicities are never expanded.
"""
from fractions import Fraction as Q
from math import comb,prod
from itertools import combinations
from collections import Counter
import argparse,json
from context import need,cost

def factor(i):return (3*(2**i-1),2)
def factors(g):return tuple(factor(i+1)for i,e in enumerate(g)for _ in range(e))
def M(g):return 3**sum(g)

def counts(z):
    d=[v-u for u,v in zip(z,z[1:])]+[0]
    return tuple(u-v for u,v in zip(d,d[1:]))

def profile(g):
    return tuple(sum(e*min(i,j+1)for j,e in enumerate(g))for i in range(len(g)+1))

def half(d):
    need(d>=1,'positive dimension')
    m=d+1
    e=[counts([m*((i==j)-(j==0))for i in range(m)])for j in range(m)]
    common=tuple(max(1,-min(z))for z in zip(*e))
    right=[tuple(a+b for a,b in zip(common,t))for t in e]
    l=2*max([M(common)]+[M(g)for g in right])
    X={common:m*l//M(common)}
    Y={}
    for j,g in enumerate(right):
        Y[g]=l*2**(m*(j==0))//(2*M(g))
        for i,(a,b)in enumerate(zip(profile(common),profile(g))):
            need(Y[g]*M(g)*2**b*2==l*2**(a+m*(i==j)),'wrong price vector')
    need(len(Y)==m and X[common]*M(common)==m*l,'multiplicity')
    return X,Y

def boundary(h):
    need(h>=3,'h >= 3')
    X={};Y={}
    l=2*3**(h+6)
    for j in range(h+1):
        v=comb(h,j)
        if (h-j)%2:
            g=(3+j,2)
            X[g]=l*v//M(g)
            need(X[g]*M(g)==l*v,'tag truncation')
        else:
            for s in (-1,1):
                g=(3+j+3*s,2-2*s)
                Y[g]=l*v//(2*M(g))
                need(min(g)>=0 and Y[g]*M(g)*2==l*v,'tag truncation')
    return X,Y

def poly(task):
    return {g:c*M(g)for g,c in task.items()}

def independent(vectors):
    """Incremental elimination over Q; includes homogeneous coordinate."""
    basis={}
    for r in vectors:
        v=list(map(Q,r))+[Q(1)]
        for j,b in basis.items():
            if v[j]:
                v=[x-v[j]*y for x,y in zip(v,b)]
        j=next((i for i,t in enumerate(v)if t),None)
        if j is None:return False
        basis[j]=[x/v[j]for x in v]
    return True

def frames(task):
    rows=list(map(profile,task))
    cols=[tuple(x-col[-1]for x in col[:-1])for col in zip(*rows)]
    return [I for m in range(1,len(cols)+1)for I in combinations(range(len(cols)),m)
            if independent([cols[i]for i in I])]

def weight_sq(task,n,lam):
    """P_A(N,lambda)^2 using rational weights and exact affine ranks."""
    need(n>0 and sum(lam)==1 and min(lam)>=0,'bad direction')
    return max(n**(len(I)-1)*prod(lam[i]**2 for i in I)for I in frames(task))

def tilt(poly_coeff,s,t):
    """Normalized generating function in the two positive variables.
    s=2**F(1), t=2**F(2). Both can be rationals."""
    return sum(b*s**i*t**j for (i,j),b in poly_coeff.items())

def split(n,m):
    if m==1:
        yield (n,),1
    else:
        for j in range(n+1):
            for y,b in split(n-j,m-1):yield (j,)+y,comb(n,j)*b

def exact(d,n):
    """Single-branch vs tagged sum, an explicit power formula."""
    m=d+1
    return Q((2*m)**n,sum(c*2**(m*min(mu))for mu,c in split(n,m)))

def hard(g):
    vals=[M(g)*2**a for a in profile(g)]
    out=[M(g)]
    for i,t in enumerate(g):
        for _ in range(t):out.append(out[-1]*2**(i+1))
    out.reverse()
    for h,x in enumerate(out):
        need(x==max(v//2**(i*h)for i,v in enumerate(vals)),'grid price')
    return out

def direct(d,n):
    """Compute the pure-left comparison directly from integer costs."""
    X,Y=half(d)
    (a,c),=X.items();ys=list(Y)
    lhs=hard(tuple(n*t for t in a))
    value=Q()
    for mu,count in split(n,d+1):
        g=tuple(sum(x*t for x,t in zip(mu,z))for z in zip(*ys))
        rhs=hard(g)
        bound=max(len(rhs),len(lhs))
        value+=count*prod(Y[u]**x for u,x in zip(ys,mu))*min(
            Q(rhs[min(i,len(rhs)-1)],lhs[min(i,len(lhs)-1)])for i in range(bound))
    return c**n/value

def boundary_checks(h):
    X,Y=boundary(h)
    need(frames(X)==[(0,),(1,),(2,),(0,1),(0,2)],'unexpected X frames')
    need(len(frames(Y))==7,'missing independence')
    for s,t in [(Q(1),Q(1)),(Q(7,6),Q(5,4)),(Q(11,10),Q(589,500)),(Q(2),Q(4))]:
        x=tilt(poly(X),s,t);y=tilt(poly(Y),s,t)
        l=2*3**(h+6)*s**3*t**2
        w=s**3/t**2
        need(y/l*2/(w+1/w)-x/l==(s-1)**h and x<=y,'polynomial identity')
    # lambda_1=lambda_2=1/(4j), N=j**h. Check the dimension term.
    j=16;n=j**h
    lam=(1-Q(1,2*j),Q(1,4*j),Q(1,4*j))
    r=weight_sq(Y,n,lam)/weight_sq(X,n,lam)
    need(r==max(1,Q(j**(h-2),16)),'scale near boundary')
    return dict(order=h,power=str(Q(1,2)-Q(1,h)),multiplicity=[sum(X.values()),sum(Y.values())],
                frames=[frames(X),frames(Y)],n=n,squared_weight_gain=str(r))

def half_checks(d,n):
    X,Y=half(d)
    need(len(frames(Y))==2**(d+1)-1 and len(frames(X))==d+1,'ranks')
    v=exact(d,n)
    need(v==direct(d,n)and v>=1,'single-branch inverse')
    return dict(d=d,n=n,power=str(Q(d,2)),price_ratio=str(v),branches=[len(X),len(Y)])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--boundary',type=int)
    cli.add_argument('--half',nargs=2,type=int,metavar=('DIM','N'))
    o=cli.parse_args()
    print(json.dumps(boundary_checks(o.boundary)if o.boundary else half_checks(*o.half)if o.half
         else dict(moving=boundary_checks(4),fixed=half_checks(2,8)),indent=2))
