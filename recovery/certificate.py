"""Exact checks of two entropy inductions. No floating-point sign tests."""
from fractions import Fraction as F
from functools import lru_cache

A = [
    10000, 9468, 9436, 9398, 9366, 9337, 9311, 9287, 9265, 9244,
    9224, 9204, 9186, 9168, 9151, 9134, 9118, 9102, 9086, 9071,
    9056, 9041, 9026, 9012, 8997, 8983, 8969, 8955, 8942, 8928,
    8914, 8901, 8887, 8874, 8861, 8848, 8834, 8821, 8808, 8795,
    8782, 8769, 8756, 8743, 8730, 8717, 8704, 8691, 8678, 8665,
]
C = [
    10000, 9486, 9456, 9422, 9392, 9366, 9342, 9320, 9300, 9281,
    9263, 9246, 9230, 9214, 9199, 9184, 9169, 9155, 9142, 9128,
    9115, 9102, 9090, 9077, 9065, 9053, 9041, 9029, 9017, 9005,
    8994, 8982, 8971, 8960, 8949, 8937, 8926, 8915, 8904, 8894,
    8883, 8872, 8861, 8850, 8840, 8829, 8818, 8808, 8797, 8787,
]
SCALE=10**20


def series(x):
    """Rational enclosure of ln(x) for 1 <= x <= 2."""
    assert F(1)<=x<=2
    u=(x-1)/(x+1)
    s=sum(2*u**j/j for j in range(1,49,2))
    rem=2*u**49/(49*(1-u*u))
    return s,s+rem


@lru_cache(None)
def ln(x):
    """Scale to [1,2], then round bounds out to a common rational grid."""
    x=F(x)
    assert x>0
    if x<1:
        a,b=ln(1/x)
        return -b,-a
    t=0
    while x>2:
        x/=2
        t+=1
    a,b=series(x)
    c,d=series(F(2))
    lo,hi=a+t*c,b+t*d
    return F((lo*SCALE)//1,SCALE),-F((-hi*SCALE)//1,SCALE)


def check(rows=A,ratio=F(29,100),targets=((2,F(41,16)),),verbose=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    assert rows[0]==10000 and 5000<min(rows)
    assert ratio>0 and rows[-1]<10000
    assert all(x>=y for x,y in zip(rows,rows[1:]))
    # P is in nats; use lower bounds to dominate the uncertainty at every
    # segment endpoint and an upper bound to certify the final code count.
    left=lo=hi=F(0)
    margins=[]
    for j,n in enumerate(rows,1):
        right=ratio*F(j,len(rows))**2
        a=F(n,10000)
        s,t=ln(2*a)
        if j>1:
            z=(1-a)*left/(1+(1-a)*left)
            assert 0<z<1
            for x in (left,right):
                line=lo+(x-left)*s
                cost=(1-a)*x*ln(1/z)[1]+ln(1/(1-z))[1]
                assert line>=cost,('segment',j,'x',x)
                margins.append(line-cost)
        lo+=(right-left)*s
        hi+=(right-left)*t
        left=right
    assert left==ratio
    # The last piece can be extended to infinity.
    assert (1-a)*ln(1/z)[1]<s
    # Every tangent line lies above this concave piecewise linear function.
    # Hence K >= product_i (m_i exp(-intercept) + 1/(2a)).
    intercept=hi-s*left
    if verbose:
        print('segments',len(rows),'checks',len(margins),'slope monotonicity OK')
        print('min line slack >',int(min(margins)*10**12),'* 10^-12 nats')
    for anchors,rate in targets:
        assert anchors>0 and rate>1/(2*a)
        margin=ln(F(anchors)/(rate-1/(2*a)))[0]-intercept
        assert margin>0,('rate',rate)
        if verbose:
            print('anchors',anchors,'factor >',rate,'log slack >',int(margin*10**9),'* 10^-9 nats')
    return intercept


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    t=F(9,16)
    for m,b in ((2,2551),(3,3545)):
        result=m*(1-t**9)+t
        assert result>F(b,1000)
        print('one line, anchors',m,'factor',result)
    check(targets=((2,F(41,16)),(2,F(25627,10000)),(3,F(35555,10000))),verbose=True)
    check(C,F(19,100),targets=((3,F(35573,10000)),),verbose=True)
    for args in (dict(rows=[10000,9000]+A[2:]),dict(targets=((2,F(2563,1000)),)),
                 dict(rows=[10000]+[8200]*49)):
        try:check(**args)
        except AssertionError:pass
        else:raise AssertionError(('accepted a broken certificate',args))
    print('rejected three invalid certificates')


if __name__=='__main__':verify()
