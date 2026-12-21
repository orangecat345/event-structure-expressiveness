"""Exact Pareto search. A timeout aborts the computation, never an exclusion."""
import argparse
from itertools import product
import json
from controllers import two_banks, paired, verify
from synth import solve


def upper(kind,n):
    powers=[2**i for i in range(1,n.bit_length()+1)]
    sizes=[(a+b+1,a,b) for a,b in product(powers,repeat=2) if n<=a+b<=2*n]
    if not sizes:return paired(n,kind)
    _,a,b=min(sizes)
    return two_banks(a,b,kind,n)


def dominates(p,q):
    return all(x<=y for x,y in zip(p,q))


def frontier(kind,n,fixed=False,timeout=120):
    assert n>=1 and kind in ('route','fifo')
    minimum=(n+(n if kind=='route' else 1)).bit_length()
    unit=None if fixed else upper(kind,n)
    cap=n+1 if fixed else unit['m']
    out={}
    for m in range(minimum,cap+1):
        for H in range(3,3*m+1):
            for D in range(1,m+1):
                if (H==3)!=(D==1) or H>3*D:continue
                if fixed and (H%2 or H<4):continue
                if fixed and H==4 and n>(m if kind=='route' else 2*(m-1)):continue
                point=(m,H,D)
                if any(dominates(p,point) for p in out):continue
                c=unit if unit and m==cap and H==3 else solve(kind,n,m,H,D,fixed,timeout)
                if c is None:continue
                assert verify(c)[:3]==point
                out[point]=c
                if (H,D)==((4,2) if fixed else (3,1)):return out
    raise AssertionError("missing universal construction")


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=['fifo','route'])
    p.add_argument('n',type=int)
    p.add_argument('--fixed',action='store_true')
    p.add_argument('--timeout',type=int,default=120)
    p.add_argument('--tables',action='store_true')
    args=vars(p.parse_args())
    tables=args.pop('tables')
    out=frontier(**args)
    print(json.dumps(list(out.values()) if tables else list(out),indent=2))
