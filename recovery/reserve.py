"""Rational lower certificates for the retained initial information curve."""
from fractions import Fraction as F
from certificate import ln

# m, t, 1-a, z, strict lower bound on 2^g
CASES = [
    (2,'0.01','0.102','0.0085','2.5387'),
    (2,'0.05','0.071','0.010','2.5165'),
    (2,'0.10','0.039','0.0078','2.5053'),
    (2,'0.15','0.016','0.0032','2.50097'),
    (2,'0.19','0.0023','0.00046','2.500026'),
    (2,'0.199','0.00017','0.000034','2.50000020'),
    (3,'0.01','0.091','0.0057','3.5322'),
    (3,'0.05','0.051','0.0051','3.5099'),
    (3,'0.10','0.018','0.0026','3.50139'),
    (3,'0.13','0.0043','0.00071','3.500091'),
    (3,'0.14','0.00076','0.000126','3.5000036'),
]


def check(m,t,epsilon,z,goal):
    t,e,z,goal=map(F,(t,epsilon,z,goal))
    assert t>=0 and 0<e<F(1,2) and 0<z<1
    a=1-e
    den=ln(2)[0]-e*ln(1/z)[1]
    num=ln(1/a)[1]
    assert den>=num>0
    w=num/den
    # exp(-x) >= 1-x and w >= omega
    lower=m*(1-w*ln(1/(1-z))[1])+1/(2*a)
    assert lower>goal>m+F(1,2)
    margin=ln(lower/goal)[0]-w*t*ln(2)[1]
    assert margin>0
    return margin


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    for case in CASES:
        margin=check(*case)
        m,t,_,_,goal=case
        print('retention',m,'t',t,'factor >',goal,'log slack >',int(10**15*margin),'* 10^-15 nats')
    for case in [(2,'0.2','0.00017','0.000034','2.50000001'),
                 (3,'0.10','0.31','0.00001','3.50139')]:
        try:check(*case)
        except AssertionError:continue
        raise AssertionError(('bad retention certificate',case))
    print('rejected invalid slope and invalid rate')


if __name__=='__main__':verify()
