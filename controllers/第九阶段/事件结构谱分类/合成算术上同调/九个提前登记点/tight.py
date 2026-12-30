from lift import need
from check import actions
from machine import controller, make, primary
from last import missing, paths
from collections import defaultdict
from itertools import product


def footprint(A, t):
    S = {i for k, i, g in t[:-1]}
    need(len(S) == len(t) - 1, "owner appears twice")
    if any(x < 256 and x.bit_count() == 7 for k, i, h in t[:-1] for x in h):
        S.update([43, 50])
    return S


def finalok(A, T):
    blocks = defaultdict(set)
    for t in T:
        for k, i, g in t[:-1]:
            blocks[i].update(g)
    jump = {}
    for t in T:
        _, i, _ = t[-2]
        a, j, _ = t[-1]
        if jump.setdefault((i, a), j) != j:
            return False
        if any(x < 256 and x >> a & 1 and x ^ (1 << a) not in A[j] for x in blocks[i]):
            return False
    return True


def tight(A, goal):
    D = {}
    for s, v in missing(A):
        for p in s:
            if p not in D:
                D[p] = [w for w in paths(A, *p, goal) if len(footprint(A, w)) <= goal]
        for T in product(*(D[p] for p in s)):
            S = set().union(*(footprint(A, w) for w in T))
            if len(S) < goal or (len(S) == goal and finalok(A, T)):
                yield S, T


def pair_up(A, P, U):
    for s, (_, r, T) in zip(P, U):
        E = primary(A, s, T)
        for j, t in enumerate(E):
            for m in range(1, 1 << (len(t) - 1)):
                left = {x for b, x in enumerate(sorted(t)) if m >> b & 1}
                M = [*E[:j], left, t - left, *E[j + 1 :]]
                if controller(make(A, M), actions) is not None:
                    return M
