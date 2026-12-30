"""Recover the lower-bound rectangle from reachable cuts and opaque code IDs."""

from itertools import product
from parity import dims, BITS, need, polar
from model import STAR, ALL


def classify(S, d, r):
    def form(s, v):
        return (s, STAR, v) if d == 0 else (STAR, s, v)

    T = S[STAR, STAR, STAR] & S[STAR, STAR, r]
    A = frozenset(s for s in BITS if any(T & S[form(s, u)] for u in ALL))
    L = frozenset(s for s in BITS if S[form(s, r)] & S[STAR, STAR, r] & S[form(s, STAR)])
    return A, L


def box(S):
    need(max(len(S[STAR, STAR, r]) for r in ALL) <= 3, "hypothesis on **z")
    a = tuple(tuple(classify(S, d, r) for r in BITS) for d in BITS)
    layers = [set().union(*(S[s, t, r] for s, t in product(ALL, repeat=2))) for r in BITS]
    need(not layers[0] & layers[1], "Z separation")
    for r, Q in enumerate(layers):
        ax, lx = a[0][r]
        ay, ly = a[1][r]
        need(len(Q) >= 4, "literal packing")
        if max(len(ax), len(ay)) <= 1:
            need(len(Q) >= 7 + 3 * (not (ax or lx)) + 3 * (not (ay or ly)), "local 7/10/13")
    return a


def choose(X, Y):
    # A retained sign set is "wide" if both signs are forced.
    dbl = [{r for F in V for r in BITS if len(F[r][0]) == 2} for V in (X, Y)]
    if len(dbl[0] | dbl[1]) < 2:
        r = min(set(BITS) - dbl[0] - dbl[1])
        return ([r] * len(X), [r] * len(Y)), "common"
    u = dbl.index({0, 1})
    need(not dbl[1 - u], "crossing doubles")
    A, B = (X, Y) if u == 0 else (Y, X)
    for F in B:
        need(F[0][0] | F[1][0] == set(BITS), "missing complementary signs")
    vec = [int(len(F[0][0]) == 2) for F in A]
    return ((vec, None) if u == 0 else (None, vec)), "row" if u == 0 else "column"


def mark(F, r):
    A, L = F[r]
    return A or L


def extract(R, D, z):
    m, n = dims(D)
    out = []
    for k in range(z):
        cells = {}
        W = [{}, {}]
        for i, j in product(range(m), range(n)):
            S = {v: R[tuple(zip((i, j, k), v))] for v in product(ALL, repeat=3)}
            a = box(S)
            for d, h in enumerate((i, j)):
                need(W[d].setdefault(h, a[d]) == a[d], "nontransportable faces")
            cells[i, j] = S
        X, Y = ([v[i] for i in range(len(v))] for v in W)
        (p, q), policy = choose(X, Y)
        I = tuple(i for i, F in enumerate(X) if p is None or mark(F, p[i]))
        J = tuple(j for j, F in enumerate(Y) if q is None or mark(F, q[j]))
        if I and J:
            polar(D, I, J)
        extra = bad = cost = 0
        for (i, j), S in cells.items():
            r = p[i] if p is not None else q[j]
            x, y = mark(X[i], r), mark(Y[j], r)
            need(
                len(x) <= 1 and len(y) <= 1 and all(s ^ t == D[i][j] for s in x for t in y),
                "mark mismatch",
            )
            missing = (i not in I) + (j not in J)
            need(missing == 2 - len(x) - len(y), "private sides")
            Q = set().union(*S.values())
            need(len(Q) >= 11 + 3 * missing, "cell underpayment")
            cost += len(Q)
            T = S[STAR, STAR, STAR] & S[STAR, STAR, r]
            losses = [
                int(u not in (S[0, STAR, STAR] | S[1, STAR, STAR]))
                + int(u not in (S[STAR, 0, STAR] | S[STAR, 1, STAR]))
                for u in T
            ]
            need(losses and min(losses) >= missing, "private witness")
            extra += missing
            bad += bool(missing)
        out.append(
            dict(
                mode=k,
                rows=I,
                cols=J,
                policy=policy,
                lower=11 * m * n + 3 * extra,
                bad=bad,
                missing=extra,
                cost=cost,
            )
        )
    return out
