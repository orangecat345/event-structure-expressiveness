"""Certified lower rate for a small graph selector from rational LP witnesses."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import argparse
import json
from pathlib import Path


def estimate(weights, edges, cover):
    """Vertices are 0..n-1. Cover rows are [list of vertices, rational weight].
    Returns (tau, certified excess bits over log2(1+tau), upper code factor).
    This exhaustive implementation is intended for small graphs.
    """
    w = tuple(map(F, weights))
    n = len(w)
    if not n or min(w)<0:
        raise ValueError('Expected nonnegative vertex weights on a nonempty graph')
    adj = [0]*n
    for i,j in edges:
        if i==j or not 0<=i<n or not 0<=j<n:
            raise ValueError('Not a simple graph')
        adj[i] |= 1<<j
        adj[j] |= 1<<i

    def members(s):
        return [i for i in range(n) if (s>>i)&1]

    def independent(s):
        return all(not (adj[i]&s) for i in members(s))

    tau = sum(w)
    paid = F(0)
    hit = [F(0)]*n
    for row,x in cover:
        x = F(x)
        if x<=0 or not row or len(set(row))!=len(row) or not all(0<=i<n for i in row):
            raise ValueError('Invalid cover row')
        if not independent(sum(1<<i for i in row)):
            raise ValueError('Colour contains an edge')
        paid += x
        for i in row:
            hit[i] += x
    if paid!=tau or min(hit)<1:
        raise ValueError('Primal coverage or objective mismatch')

    full = (1<<n)-1
    D = sum(1<<i for i in range(n) if w[i])
    family = {s: sum(w[i] for i in members(s)) for s in range(1,full+1) if independent(s)}
    if max(family.values())>1:
        raise ValueError('Dual violation')

    @lru_cache(None)
    def partition(s, energy):
        if not s:
            return F(0)
        return min((mass*(1-mass)/tau if energy else 1) + partition(s^u,energy)
                   for u,mass in family.items() if u&s==u and u&(s&-s))

    # The label given a projected class J has at most m_J completions.
    # Find integer r such that m_J * w(J)^r <= 1 for every J on the support.
    support = [s for s in family if s&D==s]
    maximal = [s for s in support if all((s | (1<<i)) not in family
                                        for i in members(D^s))]
    r = 0
    for s in support:
        count = sum(s&m==s for m in maximal)
        if count>1:
            mass = family[s]
            if mass>=1:
                raise ValueError('A tight support set had multiple extensions')
            hi = max(1,r)
            while count*mass**hi>1:
                hi *= 2
            lo = r
            while lo<hi:
                mid = (lo+hi)//2
                if count*mass**mid>1:
                    lo = mid+1
                else:
                    hi = mid
            r = lo
    p = tau/(1+tau)
    excess = p*partition(D,True)/(1+r/(1-p))
    return tau,excess,1+int(partition(full,False))


def example(n):
    # Complement of an odd cycle. Consecutive vertices form independent pairs.
    return dict(weights=['1/2']*n,
                edges=[[i,j] for i,j in combinations(range(n),2) if j-i not in (1,n-1)],
                cover=[[[i,(i+1)%n],'1/2'] for i in range(n)])


def audit():
    for n in (5,7,9,11):
        tau,excess,upper = estimate(**example(n))
        assert tau==F(n,2) and excess==F(1,(n+2)*(n+4)) and upper==(n+3)//2
        print('selector complement C%d base %s excess_bits >= %s upper %d' %
              (n,1+tau,excess,upper))
    # An edge and an isolated vertex. The dual has a zero.
    assert estimate([1,1,0],[[0,1]],[[[0,2],1],[[1],1]])==(2,0,3)
    # A full-support dual with an integral tight partition.
    assert estimate([1,1],[[0,1]],[[[0],1],[[1],1]])==(2,0,3)
    # Each negative control violates a different obligation.
    for key,value in [('edges',[]),('cover',[[[0,2],'5/2']]),
                      ('weights',[0]*5),('cover',[[[0,1],'5/2']])]:
        data=example(5)
        data[key]=value
        try:
            estimate(**data)
        except ValueError:
            continue
        raise AssertionError(key)
    print('selector certificate checks: 2 equality controls, 4 malformed certificates rejected')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path,nargs='?')
    args=parser.parse_args()
    if args.certificate:
        data=json.loads(args.certificate.read_text(encoding='utf8'),parse_float=F)
        tau,gap,upper=estimate(**data)
        print(f'{1+tau} * 2^({gap}) <= single-start rate <= {upper}')
    else:
        audit()
