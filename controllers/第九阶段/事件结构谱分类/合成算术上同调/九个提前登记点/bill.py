"""Exact price of *realizing* a prescribed cover from reset. All numeric
indices of a representative are meaningful before applying a common renaming."""

from lift import need, mixed
from machine import controller, full, make, match, theory
from tight import pair_up, tight
from last import lower, missing, paths
from sources import choices
from itertools import permutations, product


def basic(A):
    O, L, F = choices(A)
    need(
        A[43] == {255} and all(x & y != x for t in A for x, y in permutations(t, 2)), "comparable points"
    )
    need(all(len(v) <= 2 for v in O), "too many owners")
    for n in range(3):
        p, q, h = [mixed(n, i)[1] for i in [1, 2, 3]]
        need(A[min(O[p])] == {p, q} and A[min(O[h])] == {h}, "early sources")
        for x in [p, q, h]:
            origins = [(i, k) for k in range(8) if not x >> k & 1 for i in O[x | 1 << k]]
            exact = [(i, k) for i, k in origins if sum(y >> k & 1 for y in A[i]) == 1]
            need(
                len(origins) == (6 if x == h else 7) and len(exact) == (6 if x == h else 1),
                "direct incoming",
            )
            need(all(L[i, k] == min(O[x]) for i, k in origins), "nonmaximal input")
    # A witness with at most 4 extra codes is obtained below. A strictly
    # shorter realization could not use a terminal segment with >4 charges.
    P, U = lower(A, 4)
    need(P and len(P[0]) <= 4, "empty bound")
    E = match(A, P, U)
    strict = E is None
    if strict:
        need(not list(tight(A, len(P[0]))), "gap at equality")
        E = pair_up(A, P, U)
    need(E is not None and len(E) == len(P[0]) + strict <= 4, "missing matching price")
    need(
        all(e == {262} or all(x < 256 and theory[x] == (0, 0) for x in e) for e in E), "unexpected extra"
    )
    # All short lower certificates use only the reserved high levels. The
    # exceptional low obstruction uses a mandatory last pair of predecessors.
    L = sorted({x for w, _ in missing(A) for x, j in w})
    if 2 in L:
        need(L == [2] and len(E) == 2, "low obstruction")
        need(
            not list(paths(A, 2, 35, 1)) and all(r == ((2, 35),) for r, _ in missing(A)),
            "short tail for 2",
        )
    else:
        need(all(x.bit_count() >= 4 and theory[x] == (0, 0) for x in L), "unexpected level")
    return [set(t) for t in E], dict(
        extra=[sorted(e) for e in E],
        first=len(P[0]),
        strict=strict,
        gaps=L,
        choices=len(F),
        price=51 + len(E),
    )


def allocation(routes, u, v, w):
    # First choose a common registration target, then the two return targets
    # at each prescribed double-pending label. A missing singleton target
    # requires its own new registration source, shared exactly when possible.
    a, b = map(set, (u, v))
    best = None
    for base in sorted(a & b):
        opts = [[(routes[i], routes[i])] if i in routes else list(product(u, v)) for i in w]
        for T in product(*opts):
            c = a - {base} - {x for x, y in T}
            d = b - {base} - {y for x, y in T}
            key = len(c | d)
            if best is None or key < best[0]:
                best = key, c, d, base, T
    m, c, d, base, T = best
    need(len(c) <= 1 and len(d) <= 1, "residual source")
    return (len(w) - 1, m), [base, T, c, d]


def spares(z, S):
    (e, m), (_, _, c, d) = allocation(z.target, *S)
    ans = [{z.h}] if e else []
    for j in sorted(c | d):
        ans.append(({z.p} if j in c else set()) | ({z.q} if j in d else set()))
    need(len(ans) == m + e, "nonlocal splitting")
    return ans


def unsafe(A, O, X):
    # Which private base points could be charged together with an additional
    # double-pending code that supplies *both* distinct missing singleton owners?
    R = set()
    for u, v, w in X.options:
        if allocation(X.target, u, v, w)[0] != (0, 2):
            continue
        need(len(w) == 1 and w[0] in X.target and X.n == 2, "unexpected two-target case")
        g = X.target[w[0]]
        (a,) = set(u) - {g}
        (b,) = set(v) - {g}
        need(g in u and g in v and a != b, "not a two-arm case")
        for x in A[w[0]]:
            if len(O[x]) > 1:
                continue
            if (not x & X.p or x ^ X.p in A[b]) and (not x & X.q or x ^ X.q in A[a]):
                R.add(x)
    return R
