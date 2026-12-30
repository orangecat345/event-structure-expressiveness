"""Exact eventual periods for a finite multicover task.

The constraints are M z - s = b 1 with nonnegative integral facet counts
z and surplus s. Mask i stands for the vertex set given by its 1 bits.
All decisions use exact fractions and integer row/column operations.
"""

from fractions import Fraction as R
from math import lcm, gcd
from heapq import heappush, heappop
from functools import reduce
from operator import or_
import json


def need(ok, msg):
    if not ok:
        raise AssertionError(msg)


def masks(F):
    F = tuple(sorted(set(F)))
    if not F or any(type(a) != int or a < 1 for a in F):
        raise ValueError("nonempty positive masks needed")
    U = reduce(or_, F)
    if U & (U + 1):
        raise ValueError("names must be numbered from zero without gaps")
    return tuple(a for a in F if not any(a != b and not a & ~b for b in F))


def dot(x, y):
    need(len(x) == len(y), "dot size")
    return sum(a * b for a, b in zip(x, y))


def combine(C, x, n):
    need(len(C) == len(x), "combination size")
    return tuple(sum(a * c[i] for c, a in zip(C, x) if a) for i in range(n))


def base(F, n):
    return [tuple((f >> i) & 1 for i in range(n)) for f in F] + [
        tuple(-int(i == j) for i in range(n)) for j in range(n)
    ]


def price(C, m):
    return [1] * m + [0] * (len(C) - m)


def optimum(F, n, perturb):
    """Solve packing in lexicographic order for objectives 1, perturb.
    Return a dual weight vector and a cover feasible at demand 1+eps*perturb.
    A perturbation d=-C_j exposes strict dual slack or a positive primal j."""
    m = len(F)
    B = list(range(n, n + m))
    T = [
        [R((f >> i) & 1) for i in range(n)] + [R(i == j) for j in range(m)] + [R(1)]
        for i, f in enumerate(F)
    ]
    S = [[-R(x) for x in c] + [R(0)] * (m + 1) for c in ([1] * n, perturb)]
    while True:
        j = next((j for j in range(n + m) if (S[0][j], S[1][j]) < (0, 0)), None)
        if j is None:
            break
        i = min((i for i, r in enumerate(T) if r[j] > 0), key=lambda i: (T[i][-1] / T[i][j], B[i]))
        d = T[i][j]
        u = T[i] = [x / d for x in T[i]]
        B[i] = j
        for k, r in enumerate(T):
            if i != k and r[j]:
                T[k] = [x - r[j] * y for x, y in zip(r, u)]
        for k, r in enumerate(S):
            if r[j]:
                S[k] = [x - r[j] * y for x, y in zip(r, u)]
    p = [R(0)] * n
    for i, j in enumerate(B):
        if j < n:
            p[j] = T[i][-1]
    eps = min([R(1)] + [-x / y for x, y in zip(*S) if y < 0 and x > 0])
    # The last (objective) entry is harmless in the minimum above.
    z = [a + eps * b for a, b in zip(*S)]
    x = z[n:-1] + z[:n]
    D = base(F, n)
    need(min(p + x) >= 0 and min(c - dot(p, a) for a, c in zip(D, price(D, m))) >= 0, "LP positivity")
    target = [1 + eps * d for d in perturb]
    need(combine(D, x, n) == tuple(target) and sum(x[:m]) == dot(p, target) == z[-1], "LP certificate")
    need(sum(p) == S[0][-1] and dot(p, perturb) == S[1][-1], "LP objectives")
    return p, x, eps


def interior(F):
    """Certify complementary positive primal/dual solutions on all columns."""
    n = reduce(or_, F).bit_length()
    m = len(F)
    D = base(F, n)
    c = price(D, m)
    p, x, _ = optimum(F, n, [0] * n)
    tau = sum(p)
    P = [p]
    X = [x]
    for j, a in enumerate(D):
        if any(z[j] for z in X) or any(dot(u, a) < c[j] for u in P):
            continue
        u, z, e = optimum(F, n, [-v for v in a])
        need(sum(u) == tau, "changed optimum")
        if dot(u, a) < c[j]:
            P.append(u)
        else:
            z[j] += e
            need(sum(z[:m]) == tau and combine(D, z, n) == (1,) * n and z[j] > 0, "missing primal")
            X.append(z)
    u = tuple(sum(row) / len(P) for row in zip(*P))
    loss = [v - dot(u, a) for v, a in zip(c, D)]
    seeds = []
    for row in X:
        q = lcm(*(r.denominator for r in row))
        z = tuple(int(r * q) for r in row)
        need(min(z) >= 0 and combine(D, z, n) == (q,) * n and sum(z[:m]) == q * tau, "seed")
        seeds.append((q, z))
    H = tuple(map(sum, zip(*(z for q, z in seeds))))
    Q = sum(q for q, z in seeds)
    need(min(loss) >= 0 and all((s == 0) == (v > 0) for s, v in zip(loss, H)), "no strict complement")
    need(combine(D, H, n) == (Q,) * n and sum(H[:m]) == Q * tau, "padding")
    return u, loss, min(seeds), (Q, H)


def identity(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


class Lattice:
    """Diagonalize the free-column matrix with reversible integer operations.
    Smith divisibility order between successive diagonal entries is unnecessary."""

    def __init__(self, C):
        A = list(map(list, zip(*C)))
        n, m = len(A), len(C)
        U, V = identity(n), identity(m)
        t = 0
        diag = []
        while t < min(n, m):
            v = min(
                ((abs(A[i][j]), i, j) for i in range(t, n) for j in range(t, m) if A[i][j]), default=None
            )
            if v is None:
                break
            _, i, j = v
            for M in (A, U):
                M[t], M[i] = M[i], M[t]
            for M in (A, V):
                for r in M:
                    r[t], r[j] = r[j], r[t]
            if A[t][t] < 0:
                for M in (A, U):
                    M[t] = [-x for x in M[t]]
            d = A[t][t]
            for i in range(t + 1, n):
                q = A[i][t] // d
                if q:
                    for M in (A, U):
                        M[i] = [x - q * y for x, y in zip(M[i], M[t])]
            if any(r[t] for r in A[t + 1 :]):
                continue
            for j in range(t + 1, m):
                q = A[t][j] // d
                if q:
                    for M in (A, V):
                        for r in M:
                            r[j] -= q * r[t]
            if any(A[t][t + 1 :]):
                continue
            diag.append(d)
            t += 1
        need(
            all(A[i][j] == (diag[i] if i == j and i < t else 0) for i in range(n) for j in range(m)),
            "diagonal",
        )
        self.C, self.U, self.V, self.d = C, U, V, diag + [0] * (n - t)
        b = [sum(row) for row in U]
        need(all(d or not a for a, d in zip(b, self.d)), "infinite marked order")
        self.g = lcm(*(d // gcd(d, a) for d, a in zip(self.d, b) if d))
        self.mark = self.key([1] * n)
        need(all(not any(self.key(x)) for x in C), "bad quotient map")
        self.lift([self.g] * n)

    def reduce(self, x):
        return tuple(a % d if d else a for a, d in zip(x, self.d))

    def key(self, x):
        return self.reduce([dot(r, x) for r in self.U])

    def lift(self, x):
        v = [dot(r, x) for r in self.U]
        need(not any(self.reduce(v)), "class outside lattice")
        z = [a // d if d else 0 for a, d in zip(v, self.d)][: len(self.C)]
        z += [0] * (len(self.C) - len(z))
        w = [dot(r, z) for r in self.V]
        need(combine(self.C, w, len(x)) == tuple(x), "incorrect signed lift")
        return w


def shortest(L, C, c, limit, hints):
    """Dijkstra on the reachable portion of the quotient, possibly infinite.
    Stop when all multiples of the marked class have been settled."""
    need(all(k > 0 for k in c), "positive step lengths required")
    targets = {L.reduce([i * a for a in L.mark]): i for i in range(L.g)}
    need(len(targets) == L.g, "target order")
    for i in hints:
        del targets[L.reduce([i * a for a in L.mark])]
    steps = [L.key(a) for a in C]
    zero = (0,) * len(L.U)
    dist = {zero: R(0)}
    paths = {zero: (0,) * len(C)}
    heap = [(R(0), zero)]
    settled = 0
    out = dict(hints)
    while targets:
        d, u = heappop(heap)
        if d != dist[u]:
            continue
        settled += 1
        if u in targets:
            out[targets.pop(u)] = (d, paths[u])
            if not targets:
                break
        for j, z in enumerate(steps):
            v = L.reduce([x + y for x, y in zip(u, z)])
            if v not in dist or d + c[j] < dist[v]:
                if v not in dist and limit and len(dist) >= limit:
                    raise RuntimeError(
                        "quotient search limit reached, try --order-only, a verified cover or a larger --limit"
                    )
                w = list(paths[u])
                w[j] += 1
                paths[v] = tuple(w)
                dist[v] = d + c[j]
                heappush(heap, (dist[v], v))
    return out, settled


def analyze(F, tail=True, limit=100000, hints=None):
    F = masks(F)
    m = len(F)
    n = reduce(or_, F).bit_length()
    u, loss, (q, Z), (Q, H) = interior(F)
    D = base(F, n)
    tau = sum(u)
    free = [j for j, v in enumerate(loss) if v == 0]
    paid = [j for j, v in enumerate(loss) if v > 0]
    L = Lattice([D[j] for j in free])
    g = L.g
    need(not q % g and not Q % g and (tau * g).denominator == 1, "period divides seeds")
    result = dict(
        facets=F,
        vertices=n,
        dual=list(map(str, u)),
        fractional=str(tau),
        active=[F[j] for j in free if j < m],
        zero=[j - m for j in free if j >= m],
        diagonal=L.d,
        period=g,
        signed=L.lift([g] * n),
        seed=[q, Z],
        padding=[Q, H],
    )
    if not tail:
        return result
    if limit < 0:
        raise ValueError("negative limit")
    known = {}
    # A nonzero class forces positive loss. An integer cover of price
    # floor(b*tau)+1 in that class therefore settles the distance exactly.
    for b, facets in (hints or {}).items():
        need(type(b) == int and b > 0 and b % g and set(facets) <= set(F), "bad demand or facet")
        x = [facets.get(a, 0) for a in F]
        need(all(type(t) == int and t >= 0 for t in x), "invalid counts")
        y = x + [v - b for v in combine(D[:m], x, n)]
        need(min(y) >= 0 and sum(x) == int(b * tau) + 1, "hint misses lower bound")
        path = tuple(y[j] for j in paid)
        need(L.key(combine([D[j] for j in paid], path, n)) == L.key([b] * n), "wrong class")
        known[b % g] = (sum(x) - b * tau, path)
    charges, settled = shortest(L, [D[j] for j in paid], [loss[j] for j in paid], limit, known)
    witnesses = []
    stride = q // gcd(q, Q)
    for b in range(q):
        value, path = charges[b % g]
        need((value == 0) == (b % g == 0), "zero charge")
        y = [0] * len(D)
        for i, x in zip(paid, path):
            y[i] = x
        w = L.lift([b - x for x in combine(D, y, n)])
        for i, x in zip(free, w):
            y[i] = x
        need(combine(D, y, n) == (b,) * n and sum(y[:m]) == b * tau + value, "offset")
        h = max([0] + [-(z // (k * stride)) for z, k in zip(y, H) if z < 0]) * stride
        B = b + h * Q
        W = [a + h * c for a, c in zip(y, H)]
        need(
            B % q == b
            and min(W) >= 0
            and combine(D, W, n) == (B,) * n
            and sum(W[:m]) == B * tau + value,
            "tail",
        )
        witnesses.append([B, W])
    bound = max(0, 1 + max(B - q for B, _ in witnesses))
    result.update(
        offsets=[str(charges[i][0]) for i in range(g)],
        settled=settled,
        hinted=sorted(known),
        witnesses=witnesses,
        sufficient_from=bound,
    )
    return result


def at(result, b):
    """Return a certified optimal list for b if the stored padding suffices."""
    if b < 0:
        raise ValueError("negative multiplicity")
    q, Z = result["seed"]
    B, W = result["witnesses"][b % q]
    if b < B:
        raise ValueError("outside the certified tail, inspect separately")
    y = [a + ((b - B) // q) * z for a, z in zip(W, Z)]
    n = result["vertices"]
    F = result["facets"]
    cost = sum(y[: len(F)])
    need(min(y) >= 0 and combine(base(F, n), y, n) == (b,) * n, "invalid cover")
    need(cost == R(result["fractional"]) * b + R(result["offsets"][b % result["period"]]), "not optimal")
    return cost, y[: len(F)]


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("facets", nargs="+", type=lambda s: int(s, 0))
    cli.add_argument("--order-only", action="store_true")
    cli.add_argument("--at", type=int)
    cli.add_argument("--limit", type=int, default=100000, help="max discovered classes, 0 for no cap")
    a = cli.parse_args()
    if a.order_only and a.at is not None:
        cli.error("need tail for --at")
    r = analyze(a.facets, not a.order_only, a.limit)
    if a.at is not None:
        r["at"] = [a.at, *at(r, a.at)]
    print(json.dumps(r, indent=2))
