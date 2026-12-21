"""Finite estimates; asymptotic upper endpoints via repeatable blocks.
Input data are theorem certificates from the preceding concurrency study.
Only exact integer comparisons are used for the reported intervals.
"""
import argparse
from functools import lru_cache
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

if not __debug__: raise RuntimeError("Enable Python assertions")

BASE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(BASE/'concurrency'))
from profile_bounds import BASE as PAIRS, advance


def x_bounds(n):
    # The first three exact values and the profile check are external premises.
    out=[1,3,9]
    rows=PAIRS
    for i in range(3,min(n,8)+1):
        rows=advance(rows)
        out.append(rows[0][0])
    while len(out)<=n:
        out.append((5*out[-1]+1)//2)
    return out


def mixed(n,q,zero):
    """Table for i tagged Y_q copies and j original X copies at i+j<=n."""
    x=x_bounds(n) if zero else [2**i for i in range(n+1)]
    one=3*q+(4 if zero else 3)
    pair=one*one-max(0,q*q-4*q)
    @lru_cache(None)
    def lower(i,j):
        if i==0: return x[j]
        b=lower(i-1,j)
        tag=b+q*((5*b+1)//2)+lower(i-1,j+1)
        # Add X independently via the context lower bound. Only trusted
        # two-copy endpoint when j=0, not an arbitrary-context multiplier.
        if j:
            c=lower(i,j-1)
            tag=max(tag,(5*c+1)//2 if zero else 2*c)
        if (i,j)==(1,0): tag=max(tag,one)
        if (i,j)==(2,0): tag=max(tag,pair)
        return tag
    out=[]
    for i in range(n+1):
        basic=sum(comb(i,j)*F(2+5*q,2)**(i-j)*x[j] for j in range(i+1))
        low=lower(i,0)
        high=pair**(i//2)*one**(i%2)
        assert basic<=low<=high
        out.append((low,high))
    return out


def budget(n,reads):
    if not 0<=reads<=n: raise ValueError('reads outside [0,n]')
    m=n-reads
    return (2**reads*x_bounds(m)[m],2**reads*3**m)


def price(n,multiplier):
    if multiplier<1: raise ValueError('multiplier must be >= 1')
    lo,hi=zip(*(tuple(multiplier**r*x for x in budget(n,r)) for r in range(n+1)))
    return min(lo),min(hi)


def width_block(p,q,t):
    """Exact one-block minimum for a BLIND tagged pair, raised to denom(t)."""
    if t<0: raise ValueError('t must be nonnegative')
    save=max(0,p*q-2*(p+q))
    k=(3*p+3)*(3*q+3)-save
    candidates=[(k,4),(k+3,2),((3*p+4)*(3*q+4)-save,1)]
    return min((a**t.denominator*w**t.numerator,a,w) for a,w in candidates)


def check():
    print('n, Y5 any [lower,upper], Y5 exact convergence [lower,upper]')
    any_cost=mixed(8,5,False)
    exact=mixed(8,5,True)
    for i in range(1,9):
        print(i,any_cost[i],exact[i])
    assert any_cost[2]==(319,319) and exact[2]==(356,356)
    for n in range(1,9):
        for q in (0,1,4,5,7,10):
            for zero in (False,True): mixed(n,q,zero)
        for r in range(n+1):
            lo,hi=budget(n,r)
            assert lo<=hi and (n-r>3 or lo==hi)
        for s in (F(1),F(6,5),F(5,4),F(4,3),F(3,2),F(2)):
            lo,hi=price(n,s)
            assert lo<=hi
            if s<=F(5,4): assert lo==hi==(2*s)**n
    print('X^8 strict budgets by opened copies', [budget(8,r) for r in range(9)])
    for t in (F(0),F(1,16),F(1,2)):
        _,k,w=width_block(5,5,t)
        print('Y5 pair width price',t,'optimal (K,W)',(k,w))
    print('finite estimates checked')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--copies', type=int)
    parser.add_argument('--cycles',type=int,default=5,help='five-cycle branches per tagged copy')
    parser.add_argument('--opened',type=int,default=0,help='copies of X with b reading a')
    o=parser.parse_args()
    if o.copies is None: check()
    else:
        if o.copies<1 or o.cycles<0 or not 0<=o.opened<=o.copies:
            parser.error('require n>=1, q>=0 and 0<=opened<=n')
        print('X with specified reads, strict',budget(o.copies,o.opened))
        for zero in (False,True):
            print('blind Y',o.cycles,'strict' if zero else 'any',mixed(o.copies,o.cycles,zero)[-1])
