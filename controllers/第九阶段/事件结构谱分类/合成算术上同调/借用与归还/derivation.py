"""Exact fractional covering, partitions at fixed price, and the derivative.
Input facets are nonnegative masks on consecutive vertices. No floating point
numbers are used when deciding feasibility, optimality or equality."""

from fractions import Fraction as R
from itertools import combinations, product
from functools import lru_cache
from math import lcm, prod
import json


def need(x, s):
    if not x:
        raise AssertionError(s)


def bits(s):
    while s:
        a = s & -s
        yield a
        s ^= a


def maximal(E):
    T = set(E) - {0}
    return tuple(sorted(x for x in T if not any(y != x and not x & ~y for y in T)))


def simple(n, k):
    return tuple(sum(1 << i for i in J) for J in combinations(range(n), min(n, k)))


def meet(faces, S):
    return maximal(z & S for z in faces)


def subparts(S):
    """All nonempty subsets containing the least active bit, S included."""
    b = S & -S
    Q = S ^ b
    r = Q
    while True:
        yield b | r
        if not r:
            break
        r = (r - 1) & Q


def times(F, G):
    X = tuple(bits(union(F)))
    Y = tuple(bits(union(G)))
    return tuple(
        sorted(
            sum(
                1 << (i * len(Y) + j)
                for i, u in enumerate(X)
                for j, v in enumerate(Y)
                if u & a and v & b
            )
            for a, b in product(F, G)
        )
    )


def union(F):
    z = 0
    for x in F:
        z |= x
    return z


@lru_cache(None)
def lp(F):
    """Bland's rule on the vertex packing LP. Verify exact primal and dual
    witnesses before returning the common value."""
    X = tuple(bits(union(F)))
    n = len(X)
    m = len(F)
    B = list(range(n, n + m))
    T = [[R(bool(x & e)) for x in X] + [R(i == j) for j in range(m)] + [R(1)] for i, e in enumerate(F)]
    S = [R(-1)] * n + [R(0)] * (m + 1)
    while True:
        j = next((j for j, v in enumerate(S[:-1]) if v < 0), None)
        if j is None:
            break
        i = min((i for i, r in enumerate(T) if r[j] > 0), key=lambda i: (T[i][-1] / T[i][j], B[i]))
        d = T[i][j]
        U = T[i] = [x / d for x in T[i]]
        B[i] = j
        for r in range(m):
            if r != i and T[r][j]:
                v = T[r][j]
                T[r] = [x - v * y for x, y in zip(T[r], U)]
        S = [x - S[j] * y for x, y in zip(S, U)]
    p = {x: R(0) for x in X}
    for i, j in enumerate(B):
        if j < n:
            p[X[j]] = T[i][-1]
    w = dict(zip(F, S[n:-1]))
    need(all(x >= 0 for x in (*p.values(), *w.values())), "negative")
    need(all(sum(p[x] for x in bits(e)) <= 1 for e in F), "invalid packing")
    need(all(sum(v for e, v in w.items() if e & x) >= 1 for x in X), "invalid cover")
    need(sum(p.values()) == sum(w.values()) == S[-1], "duality")
    return S[-1], p, w


def exact_cost(values):
    m = lcm(*(x.denominator for x in values))
    return prod((x ** int(m * x) for x in values), start=R(1)), m


def less(a, b):
    x, i = exact_cost(a)
    y, j = exact_cost(b)
    return x**j < y**i


def derivation(F, show=False):
    F = maximal(F)
    full = union(F)

    @lru_cache(None)
    def tau(s):
        return lp(meet(F, s))[0]

    @lru_cache(None)
    def d(s):
        if not s:
            return 0
        return 1 + min(d(s & ~e) for e in F if e & (s & -s))

    @lru_cache(None)
    def best(s):
        if not s:
            return (), ()
        cost, partition = (tau(s),), (s,)
        for r in subparts(s):
            if r == s or tau(s) != tau(r) + tau(s ^ r):
                continue
            values, blocks = best(s ^ r)
            p = (tau(r),) + values
            if less(p, cost):
                cost, partition = p, (r,) + blocks
        return cost, partition

    V, S = best(full)
    x, i = exact_cost(V)
    need((d(full) == tau(full)) == (x == 1), "zero theorem")
    z = dict(
        vertices=full.bit_count(),
        facets=len(F),
        integer=d(full),
        fractional=str(tau(full)),
        blocks=S,
        prices=list(map(str, V)),
        derivative=dict(exp=str(x), denominator=i),
    )
    if show:
        _, p, w = lp(F)
        z.update(packing={k: str(v) for k, v in p.items()}, cover={k: str(v) for k, v in w.items() if v})
    return z


def partition_list(s):
    if not s:
        yield ()
        return
    for r in subparts(s):
        for z in partition_list(s ^ r):
            yield (r,) + z


def certified_partition(F, S):
    return sum(lp(meet(F, w))[0] for w in S) == lp(F)[0]


def slice_test(F, G, part):
    """Check each positive context, preserving *all* names on the line."""

    def positive(F):
        return [i for i, x in enumerate(bits(union(F))) if lp(F)[1][x] > 0]

    m = union(F).bit_count()
    n = union(G).bit_count()
    nzero = 0
    slices = 0
    for j in positive(G):
        z = [sum(1 << i for i in range(m) if s & (1 << (i * n + j))) for s in part]
        need(certified_partition(F, list(filter(None, z))), "vertical partition")
        nzero += m - len(positive(F))
        slices += 1
    for i in positive(F):
        z = [(s >> (i * n)) & ((1 << n) - 1) for s in part]
        need(certified_partition(G, list(filter(None, z))), "horizontal partition")
        nzero += n - len(positive(G))
        slices += 1
    return slices, nzero


def audit(F, G, all_partitions=True):
    A = derivation(F)
    B = derivation(G)
    K = times(F, G)
    C = derivation(K)
    a, b = R(A["fractional"]), R(B["fractional"])
    P = [R(x) * R(y) for x, y in product(A["prices"], B["prices"])]
    T = list(map(R, C["prices"]))
    need(R(C["fractional"]) == a * b and not less(P, T) and not less(T, P), "Leibniz")
    tested = saturated = lines = free = 0
    if all_partitions:
        for part in partition_list(union(K)):
            tested += 1
            if certified_partition(K, part):
                saturated += 1
                q, r = slice_test(F, G, part)
                lines += q
                free += r
    return dict(
        left=A,
        right=B,
        result=C,
        partitions=tested,
        saturated=saturated,
        positive_contexts=lines,
        zero_mass_entries=free,
    )


def cases():
    nine = maximal(simple(9, 2) + simple(4, 3) + tuple(e << 4 for e in simple(5, 3)))
    six = tuple(sum(1 << int(i) for i in w) for w in "012 013 235 234 145 024 134 125 035 045".split())
    D = derivation(nine, True)
    E = derivation(six, True)
    need(D["prices"] == ["4/3", "5/3"] and E["prices"] == ["2"], "derivative")
    return dict(nine=D, six=E)


if __name__ == "__main__":
    print(json.dumps(cases(), sort_keys=True))
