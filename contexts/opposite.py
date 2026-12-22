"""Two different coordinate labels at the ends of one edge."""
from itertools import product
import prime_grouped as pg
import parity as par
from parity import Parity,carry,ordinary


def graph(p):
    # A small explicit K_{p,p^p}. Used only for p=2,3.
    assignments=list(product(range(p),repeat=p))
    edges={(i,p+j):(a[i],i,None,None) for i in range(p) for j,a in enumerate(assignments)}
    for j,a in enumerate(assignments):
        for k in range(p):
            assert edges[k,p+j][:2]==(a[k],k)
    return p+len(assignments),edges


def size(p,r):
    # Each macro vertex is replaced by m copies. A minority label can
    # never invalidate the guarantee on the largest label class.
    L=(4*r*p-1).bit_length()
    d=4*p*p*L
    m=r*d
    assert 1<<L>=4*r*p and d*d>=p*p*(2*d*L+1)
    return m


def explicit():
    for p in (2,3):
        n,edges=graph(p)
        if p==2:
            count=0
            for f in product(range(p),repeat=n):
                assert any((f[t],f[s])==label[:2] for (t,s),label in edges.items())
                count+=1
            print('Opposite ends, assignments',count)
        B=Parity(pg.Hyper(0,3,2,0,{}),p,1,n,edges)
        L,stats=pg.dag(B)
        assert len({B.strict(F) for F in L})==1<<p
        witness=carry(B,L)
        assert witness==len(edges)*(1<<(4*p-4))
        print('Opposite ends',p,'bits: vertices/edges/events/network/witnesses/widths',
              n,len(edges),len(B.events),stats,witness,sorted(ordinary(B,L).items()))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for p in range(1,4097):
        for r in (1,2,5,1<<p):
            assert size(p,r)%r==0
    print('Opposite end sample bounds',[(p,r,size(p,r)) for p,r in ((1,1),(2,1),(3,2),(5,10))])
    explicit()
    par.small(mixed=True)
    par.joint(mixed=True)


if __name__=='__main__':check()
