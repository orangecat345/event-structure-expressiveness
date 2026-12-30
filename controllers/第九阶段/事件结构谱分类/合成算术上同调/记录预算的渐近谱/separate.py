"""Certified intervals and exact finite context ratios in the exchange family."""
import argparse,json
from math import comb,prod
from fractions import Fraction as Q
from context import need

def bits(n):return (n-1).bit_length()

def powers(n,na=12,nb=5,nc=6,p=2):
    """Endpoint envelope without enumerating exponentially many tags.
    A numerator breakpoint suffices, test all for an independent cross-check.
    """
    m=p+1
    need(type(n)is int and n>0 and p>=2 and na>nc>=nb>=m+2,'bad task')
    # Choose the common scale divisible by every endpoint denominator.
    scale=(6 if (na,nb,nc,p)==(12,5,6,2)else m*m)**n
    entries={}
    lefts=set()
    for j in range(n+1):
        w=comb(n,j)*nb**j
        M=m**(2*n-j)
        e=[na**j*(nb*nc)**(n-j),nc**j*(nb*na)**(n-j)]
        for i,z in enumerate(e):
            bp,left=divmod(z*scale,M)
            need(not left and bp>scale,'scale must divide exactly')
            if i==0:lefts.add(bp)
            entries.setdefault(bp,[0,0])[i]+=M*w
    slopes=[(nb*m+m*m)**n]*2
    base=[0,0]
    best=None;best_all=None
    for bp,(l,r)in sorted(entries.items()):
        x=base[0]+bp*slopes[0];y=base[1]+bp*slopes[1]
        need(x>=y>0,'direction of the exchange inequality')
        if best_all is None or x*best_all[1]>y*best_all[0]:best_all=x,y
        if bp in lefts and (best is None or x*best[1]>y*best[0]):best=x,y,bp
        for i,w in enumerate((l,r)):
            base[i]+=bp*w;slopes[i]-=w
    need(slopes==[0,0]and base==[scale*(nb*(na+nc))**n]*2,'incorrect final slope')
    x,y,bp=best
    need(x*best_all[1]==y*best_all[0]and bp-scale>=2 and scale-1>=p**(2*n),'witness')
    return dict(n=n,ratio=str(Q(x,y)),codes=[x,y],bits=[bits(x),bits(y)],extra=[bp-scale,scale-1],
                budget=scale-1,edges=len(entries),left_edges=len(lefts))

def ratio(n,a,b):
    """Independent expression in normalized coordinates, for small n."""
    a,b=map(Q,(a,b))
    weights=[comb(n,j)for j in range(n+1)]
    u=[a**j for j in range(n+1)];v=[b**j for j in range(n+1)]
    def sample(t):
        s=[t*q for q in v]
        def cost(d):return sum(w*min(x,y)for w,x,y in zip(weights,u,d))
        return cost(s)/cost(reversed(s))
    return max(sample((a/b)**j)for j in range(n+1))

def summary(n):
    w=powers(n)
    b=w['bits']
    # A rational bracket for the growth as a price ratio, no floating powers.
    v=Q(w['ratio']);unit=10**8
    return dict(n=n,bits=b,gain=b[0]-b[1],ratio_floor_1e8=int(v*unit),
                witness_parameter_bits=[x.bit_length()for x in w['extra']])

SCALE=10**36

def down(x):
    return Q(int(x*SCALE),SCALE)
def up(x):
    return down(x)+Q(1,SCALE)

def log_bounds(x):
    """Atanh series with an explicit geometric remainder, 1 < x <= 2."""
    z=(x-1)/(x+1)
    need(0<z<=Q(1,3),'log range')
    s=Q(0)
    for i in range(42):s+=2*z**(2*i+1)/(2*i+1)
    return down(s),up(s+2*z**85/(85*(1-z*z)))

def exp_bounds(x,y):
    """Positive series, next-term ratios at most 1/38 after term 37."""
    need(0<=x<=y<=1,'exp range')
    def sum36(t):
        a=b=Q(1)
        for i in range(1,37):a*=t/i;b+=a
        return b,a
    l,_=sum36(x);r,t=sum36(y)
    return down(l),up(r+t*y/37*Q(38,37))

def bracket():
    a,A=log_bounds(Q(2));b,B=log_bounds(Q(5,3))
    def sinh(x,y):
        u,v=exp_bounds(x,y)
        return (u-1/u)/2,(v-1/v)/2
    def sign(t):
        c,C=sinh(b*(1-t),B*(1-t));d,D=sinh(a*t,A*t)
        return a*c-B*D,A*C-b*d
    left=Q('0.497795067459607399993728');right=left+Q(1,10**24)
    lo=Q('1.0445571204900895507275');hi=lo+Q(1,10**22)
    need(sign(left)[0]>0 and sign(right)[1]<0,'derivative does not change sign')
    u,U=exp_bounds(a*left,A*right)
    v,V=exp_bounds(b*left,B*right)
    lower=(5*u+3*v)/(5+3*U*V)
    upper=(5*U+3*V)/(5+3*u*v)
    need(lo<lower<=upper<hi,'ratio missed')
    return dict(t_open=list(map(str,[left,right])),R_open=list(map(str,[lo,hi])),
                log_terms=42,exp_degree=36,round_digits=36)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--copies',type=int)
    ns=cli.parse_args()
    if ns.copies is not None and not 1<=ns.copies<=1000:cli.error('use 1 to 1000 copies')
    print(json.dumps(powers(ns.copies) if ns.copies else dict(bracket=bracket(),
                    costs=[summary(i)for i in (1,2,3,4,8,16,32,64,128,256,512)]),indent=2))
