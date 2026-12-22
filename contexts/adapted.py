"""Arithmetic for triangle-free obstructions to adapted colourings."""
from math import isqrt


def order(q):
    # t=2^k, k not a multiple of three, t>=256*q*sqrt(L).
    L=(2*q-1).bit_length()
    b=(256*q)**2*L
    k=isqrt(b-1).bit_length()
    k+=int(k%3==0)
    t=1<<k
    assert k%3 and b<=t*t<16*b
    n=t**3
    d=t//2*(t//2-1)
    r=(n+q-1)//q
    # 2e(S)/r >= d r/n - 13 t >= 8 q L
    assert 8*d>=t*t and t>=208*q
    assert d*r>=(13*t+8*q*L)*n
    assert 2*r*q<=4*n
    return n,n*d//2


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for q in range(1,10001):
        n,m=order(q)
        if q<8:continue
        # n0<q^3/512, at most floor(q/2) disjoint large neighborhoods.
        max_blocks=((q**3-1)//512)//((q*q+63)//64)
        assert 8*max_blocks<q and max_blocks+(q+1)//2<=q
        # Degree < q^2/64. Event risk <=4/q^2, x=8/q^2, dx<=1/4.
        D=2*((q*q-1)//64)
        assert 8<q*q and 32*D<=q*q and 6*q*q<=8*(q*q-8*D)
        assert (q//2)**3*27>=q**3
        assert n*512>=q**3 and m*512*128*27>=q**5
    print('Adapted colouring estimates: 1..10000 labels, sample bounds',
          [order(q) for q in (2,3,16)])


if __name__=='__main__':check()
