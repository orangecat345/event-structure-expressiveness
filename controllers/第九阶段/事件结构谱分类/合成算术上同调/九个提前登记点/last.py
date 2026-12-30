"""Lower bounds via the last segment of a path that uses extra codes.
Codes 44..50 stand for the nonempty registrations with empty pending mask."""

from lift import need
from sources import choices
from itertools import product


def missing(A):
    O, b, f = choices(A)
    for t in product(*(f[g] for g in f)):
        P = {**b, **dict(zip(f, t))}
        got = {
            (x ^ (1 << k), P[i, k]) for i, g in enumerate(A) for x in g for k in range(8) if x >> k & 1
        }
        R = [(x, j) for x in range(255) for j in sorted(O[x]) if (x, j) not in got]
        yield tuple(R), dict(zip(f, t))


def owner(O, S):
    if any(len(O[x]) != 1 for x in S):
        return None
    p = {j for x in S for j in O[x]}
    if len(p) != 1:
        return None
    return next(iter(p))


def paths(A, x, j, cap=7):
    O, b, f = choices(A)
    t = next(iter(O[255]))

    def visit(label, g, path, poss):
        for a in range(8):
            if not poss >> a & 1:
                continue
            Z = frozenset(y ^ (1 << a) for y in g if y >> a & 1)
            if not Z:
                continue
            if x in Z:
                if path and Z <= A[j]:
                    yield path + [(a, j, Z)]
                continue
            if len(path) >= cap:
                continue
            v = owner(O, Z)
            if v is None:
                continue
            if not any(y & x == x for y in Z):
                continue
            yield from visit(v, Z, path + [(a, v, Z)], poss ^ (1 << a))

    for i, g in enumerate(A):
        if any(y & x == x for y in g):
            yield from visit(i, g, [], 255 ^ x)
    if cap >= 2:
        yield from visit(t, {255}, [(10, 50, frozenset([262])), (11, t, frozenset([255]))], 255 ^ x)


def pathgroups(A, x, j, cap=7):
    z = list(paths(A, x, j, cap))
    T = {}
    for t in z:
        V = frozenset(v for a, v, h in t[:-1])
        need(len(V) == len(t) - 1, "repeated owner")
        if any(x < 256 and x.bit_count() == 7 for a, v, h in t[:-1] for x in h):
            V = V | {50, next(i for i, c in enumerate(A) if 255 in c)}
        if V not in T:
            T[V] = t
    return sorted(T.items(), key=lambda t: (len(t[0]), sorted(t[0])))


def lower(A, cap=7):
    dom = list(missing(A))
    D = {p: pathgroups(A, *p, cap) for r, a in dom for p in r}
    P = []
    U = []
    for r, a in dom:
        for w in product(*(D[q] for q in r)):
            S = set().union(*(t[0] for t in w))
            if P and len(S) > len(P[0]):
                continue
            if not P or len(S) < len(P[0]):
                P = []
                U = []
            P.append(S)
            U.append((a, r, [t[1] for t in w]))
    return P, U
