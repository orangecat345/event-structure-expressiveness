"""Propagate lower bounds on (code count, persistent clique size).

Pairs generate an upward-closed relaxation. A pair in the output is not an
implementation. Only the absence of a dominating pair proves impossibility.
"""
from itertools import product

BASE = ((9, 9), (11, 8), (12, 6), (14, 5), (15, 4))


def frontier(pairs):
    minima = {}
    for k, w in pairs:
        if k not in minima or w < minima[k]:
            minima[k] = w
    out = []
    for k, w in sorted(minima.items()):
        if not out or w < out[-1][1]:
            out.append((k, w))
    return tuple(out)


def advance(prev):
    a = prev[0][0]
    # The third summand stops decreasing at ceil((a+p)/2).
    left = frontier((e+u, p+max(0, p+a-2*u))
                    for e, p in prev
                    for u in range(max(p, (a+1)//2), max(p, (p+a+1)//2)+1))
    return frontier((x+d, y+q) for x, y in left for d, q in prev)


def by_clique_budget(prev):
    # Independent direction: for a fixed clique cap w and slice budgets
    # p, q, spend as few extra codes as possible. No pruning of the left sum.
    a = prev[0][0]
    rows = []
    for w in range(2*prev[-1][1], 3*prev[0][1]+1):
        cost = min(e+d+max(p, (a+1)//2, (a+2*p+q-w+1)//2)
                   for (e, p), (d, q) in product(prev, repeat=2) if p+q <= w)
        if not rows or cost < rows[-1][0]:
            rows.append((cost, w))
    return tuple(reversed(rows))


def check():
    prev = BASE
    for n in range(3, 13):
        rows = advance(prev)
        if n <= 8 and rows != by_clique_budget(prev):
            raise ValueError(('dual computation failed', n))
        if n == 3:
            print('Three-copy lower profile', rows)
        k = rows[0][0]
        weight = min(x+y for x, y in rows)
        if k < (5*prev[0][0]+1)//2 or rows[-1][1] != 2**n or k > 3**n:
            raise ValueError(('invalid profile', n))
        print('n', n, 'zero-record bounds', k, 3**n, 'min sum bound', weight,
              'profile points', len(rows))
        prev = rows


if __name__ == '__main__':
    check()
