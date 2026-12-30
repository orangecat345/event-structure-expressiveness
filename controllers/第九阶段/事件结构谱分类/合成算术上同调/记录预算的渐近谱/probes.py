"""Sparse context probes for a geometric sum of price tests, and sharp sizes.
All numerical certificates use exact integers or positive rational numbers.
"""
import argparse,json
from fractions import Fraction as Q
from math import lcm,ceil,prod,comb
from context import need,cost
from overhead import factor

def binary(n):
    need(type(n)is int and n>=1,'expected positive number of copies')
    return [(p*p-1,p)for p in [2**(2**i)for i in range(n.bit_length())]]

def exact_size(n,direct=False):
    u=binary(n);w=2**n
    states={0}
    for k,p in u:
        need(k==p*p-1,'wrong table spread')
        states|={j+p.bit_length()-1 for j in states}
    H={n-s for s in states if s<=n}
    need(H==set(range(n+1)) and 2**(len(u)-1)<n+1<=2**len(u),'subset cover')
    left=2**n*6**n*prod((p+1)*p for k,p in u)//w
    if direct:
        x=2**n*cost([factor(1)]*n+u,w)
        y=sum(comb(n,j)*6**(n-j)*cost([factor(2)]*j+u,w)for j in range(n+1))
        need(left==x==y,'did not attain context ratio')
    return dict(n=n,generators=len(u),widths=len(H),state_bits=(left-1).bit_length(),
                direct=direct,parameters=u if n<=64 else None)

def hierarchy(p,ratios,vmax):
    """All slopes share p. Ratios strictly increasing. Ideal S_i(W_i)*W_i^-theta_i
    computed exactly by choosing W_i a power of p. Round each factor upwards.
    """
    ratios=list(map(Q,ratios))
    need(ratios and ratios[0]==1 and all(a<b for a,b in zip(ratios,ratios[1:])),
         'first ratio 1 then strictly increasing')
    h=0
    while p**h<vmax:h+=1
    residual=(1<<h.bit_length())-1 if h else 1
    M=1;u=[];error=Q(1)
    for r in ratios[1:]:
        for j in range(residual.bit_length()):
            q=p**(2**j);x=r**(2**j);d=ceil(x)
            u.append(((q+1)*(d-1),q));M*=q+1
            error*=d/x
    A=[];W=[]
    for i,r in enumerate(ratios):
        e=h+residual*(len(ratios)-i-1)
        W.append(p**e)
        A.append(M*prod(min(r,t)**residual for t in ratios[1:])/r**e)
    return u,W,A,error

def synthesize(p,ratios,coeff,vmax):
    """Achieve min_i coeff_i v^theta_i on all v=p^h<=vmax up to a common scale.
    W_i also works for intermediate v, with an extra factor bounded by max(ratios).
    """
    coeff=list(map(Q,coeff))
    need(p>=2 and vmax>=1 and len(ratios)==len(coeff)and min(coeff)>0,'parameters')
    u,levels,amp,error=hierarchy(p,ratios,vmax)
    # Largest level gives the lcm since they are powers of p.
    W=4*lcm(*levels)**2
    R=ceil(max([Q(1),coeff[0]]+[2*c/a for a,c in zip(amp,coeff)]))
    E=1;extra=[]
    for s,c,l in zip(amp,coeff,levels):
        q=W//l
        d=ceil(R*s/c)
        need(q*l==W and q*q>W and d>=2,'bad selector factor')
        extra.append(((q+1)*(d-1),q));E*=(q+1)*d
    return u+extra,W,Q(E,R),error

def check(p,ratios,coeff,n):
    u,w,scale,error=synthesize(p,ratios,coeff,p**n)
    ratios=list(map(Q,ratios))
    check_values=[]
    for j in range(n+1):
        v=p**j
        rate=cost(u,w//v)/scale/min(c*r**j for c,r in zip(coeff,ratios))
        need(Q(1,2)<=rate<=error,'failed to reconstruct test at a breakpoint')
        check_values.append(rate)
        if j>0 and v-1>v//p:
            # Compare to neighboring grid points with exact rational powers.
            fee=cost(u,w//(v-1))/scale
            upper=min(c*r**j for c,r in zip(coeff,ratios))
            lower=min(c*r**(j-1)for c,r in zip(coeff,ratios))
            need(lower/2<=fee<=upper*error,'off grid')
    return dict(p=p,n=n,steps=len(ratios),factors=len(u),
                input_bits=w.bit_length()+sum(x.bit_length()for f in u for x in f),
                low=str(min(check_values)),high=str(max(check_values)),ceiling=str(error))

def demo(n=8):
    return check(2,[1,Q(5,3),2,4],[2**n,2**(n//2),3,1],n)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--size',type=int,default=8)
    ap.add_argument('--menu',type=int,default=8)
    opt=ap.parse_args()
    if not 0<opt.size<=5000 or not 0<opt.menu<=100:ap.error('expected --size 1..5000, --menu 1..100')
    print(json.dumps(dict(sizes=exact_size(opt.size,opt.size<=24),menu=demo(opt.menu)),indent=2))
