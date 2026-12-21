"""Reproduce strict logarithmic bounds by comparing positive integers."""
from fractions import Fraction as F
from math import lcm, prod, log2


def weighted_entropy(weight,x):
    """A list of terms c*log2(a), all rational and a>0."""
    assert 0<=x<=1
    return [(-weight*q,q) for q in (x,1-x) if q]


def g(p,x,weight=F(1)):
    return weighted_entropy(weight,x)+weighted_entropy(-weight*p,x/p)


def certify(terms,bound):
    # Clear the exponents before exponentiating. Even the strict sign is exact.
    terms=terms+[(-bound,F(2))]
    scale=lcm(*(c.denominator for c,q in terms))
    nums,dens=[],[]
    for c,q in terms:
        k=int(scale*c)
        a,b=q.as_integer_ratio()
        if k<0:a,b,k=b,a,-k
        nums.append(a**k)
        dens.append(b**k)
    numerator,denominator=prod(nums),prod(dens)
    assert numerator>denominator
    return scale


def certificates():
    for p,t,d,s_floor,r_floor in (
        (F(1,8),F(1,160),F(1,4),F(19,1000),F(23,1000)),
        (F(3,20),F(1729,100000),F(1,2),F(1,20),None),
    ):
        c1=certify(g(p,2*t,F(1,2)),s_floor)
        c2=certify(g(p,p*d)+weighted_entropy(-F(1,2)-t,t/(F(1,2)+t)),s_floor+p*d)
        if r_floor is None:
            print('subexponential W: liminf s >',s_floor,'scales',c1,c2)
        else:
            c3=certify(weighted_entropy(-p,d),r_floor-p)
            print('finite: s >',s_floor,'or r >',r_floor,'scales',c1,c2,c3)


def entropy(t):
    if t<=0:return 0.
    if t>=.5:return 1.
    return -t*log2(t)-(1-t)*log2(1-t)


def rate(s,p,batches=2):
    """Floating-point illustration of (1)-(7), not used in strict comparisons."""
    if not (s>=0 and 0<p<1 and batches>=1 and 2*p<batches):
        raise ValueError('require s>=0, 0<p<1 and batch probability below 1/2')
    x=0.
    b=p/batches
    ell=-log2(b)
    for j in range(batches):
        a=j*b
        # The first term vanishes for a single batch. A finer single-batch
        # certificate, with exact comparisons, is given above.
        outside=1/log2((1-b)/(p-b)) if p>b else 0.
        e=min(1.,(s+x)*(outside+1/log2((1-a)/(p-a))))
        x=min(1.,((ell+1)*entropy(e)+ell*e+s)/(ell-1))
    return p*(1-entropy((s+x)/(p*-log2(p))))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    certificates()
    for exponent in (10,20,30,40,50,60,70):
        s=2.**(-exponent)
        r,b,p=max((rate(s,i/1000,j),j,i/1000) for j in (1,2,3) for i in range(1,min(j*500,1000)))
        print('illustration s=2^(-%d)'%exponent,'batches',b,'p=%.3f r>=%.6f'%(p,r))
