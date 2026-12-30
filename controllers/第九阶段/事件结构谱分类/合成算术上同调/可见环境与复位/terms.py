from itertools import product
from math import prod
from visible import (
    choices,
    need,
    bases,
    details,
    signature,
    local_holes,
    basepaths,
    bucket,
    mixedpaths,
    make,
    theory,
)
from tails import opt, check_low, compact, candidates, distributions, shots
from device import replay, images
from bill import basic
from bill import allocation
from collections import Counter, defaultdict
import hashlib


def fixed_init(A):
    # All maximal supports on the pre-publication and post-publication point
    # are singletons, including after lifting. Checked for every local choice.
    O, b, f = choices(A)
    need(A[43] == {255} and len(O[0]) == 1 and A[min(O[0])] == {0}, "publication route")
    return O


def local_cases(A, z):
    C = Counter()
    ids = {}
    prices = defaultdict(Counter)
    for no, t in enumerate(z.options):
        u, v, w = t
        key = signature(z, t)
        need(43 not in set(u + v + w), "post-publication singleton")
        # Recompute every directly available target of a transition from
        # one of the 51 primary rows into the three affected physical cuts.
        single = set(u) & set(v)
        alpha = set(single)
        beta = set(single)
        for i in w:
            for a, G in [(z.p, beta), (z.q, alpha)]:
                D = {x ^ a for x in A[i] if x & a}
                N = {j for j in (v if a == z.p else u) if D <= A[j]}
                need(N, "blocked direct source")
                if D:
                    need(len(N) == 1 and D == A[next(iter(N))], "old full image")
                G.update(N)
        expected = set(local_holes(z, t))
        o = 263 + 3 * z.n
        low = {(o, i) for i in set(u) - alpha} | {(o + 1, i) for i in set(v) - beta}
        need(expected == low and bool(low) == (key is not None), "direct arrivals")
        need(all(len(u if a == o else v) == 2 for a, j in low), "saturated demands")
        C[key] += 1
        ids[key] = no
        prices[key][sum(allocation(z.target, *t)[0])] += 1
    return C, ids, prices


def instance(A, Z, B, R, L, check=True):
    P = {d: v for z, t in zip(Z, L) for d, v in mixedpaths(z, t, A).items()}
    H = make(A, [], L)
    S, T, C = opt(H, B, P, R)
    if check:
        need(check_low(H, B, P, len(S) - 1) is None, "strict budget not excluded")
        for g in S:
            need(not any(h <= g for h in A), "a spare covers an entire old row")
            for x in g:
                if x >= 256:
                    need(
                        any(x == 265 + 3 * z.n and signature(z, t) for z, t in zip(Z, L)),
                        "inactive registration",
                    )
                if x < 256:
                    need(
                        theory[x] == (0, 0)
                        or any(x in (z.p, z.q) and signature(z, t) for z, t in zip(Z, L)),
                        "foreign input",
                    )
        replay(H, S, T, C)
    return H, S, T, C, P


def no_shared(H, B, P, k, point=271):
    # If the two charged labels never have to share this projected physical
    # point, try all grouped suffixes, even when actions in the middle
    # cannot be implemented together.
    for mix in product(*P.values()):
        for base in candidates(B, k):
            L = base + mix
            for S, idx in distributions(L, k):
                if sum(point in g for g in S) >= 2:
                    continue
                if shots(H, L, S, idx) is not None:
                    return False
    return True


def project(A, Z, L):
    M = make(A, [], L)
    O, E = images(M)
    return [
        (y, i)
        for y, m in enumerate(O)
        for i in m
        if len(m) == 2 and not any(y in D and D <= M[i] for row in E for D in row.values())
    ]


def trace(b, A, check=True):
    fixed_init(A)
    _, Z, _ = details(b, A)
    B = basepaths(A)
    R = compact(bucket(A))
    n = basic(A)[1]["price"]
    G = [local_cases(A, z) for z in Z]
    out = Counter()
    special = 0
    sample = {}
    runs = 0
    digest = hashlib.sha256()
    for keys in product(*(list(g[0]) for g in G)):
        indices = tuple(g[1][k] for g, k in zip(G, keys))
        L = [z.options[i] for z, i in zip(Z, indices)]
        H, S, T, C, P = instance(A, Z, B, R, L, check)
        runs += 1
        cost = len(S)
        data = (indices, [sorted(t) for t in S], sorted(T.items()), C)
        digest.update(str(data).encode("ascii"))
        need(set(project(A, Z, L)) == set(B) | set(P), "full projected demands")
        if cost not in sample:
            sample[cost] = data
        need((cost == 0) == (not (B or P)), "zero overhead")
        replay(H, S, T, C, 3)
        if sum(map(len, S)) != len(set().union(*S)):
            need(cost == 2 and S[0] & S[1] == {271} and no_shared(H, B, P, 2), "forced overlap")
            special += prod(g[0][k] for g, k in zip(G, keys))
        for price in product(*(list(g[2][k].items()) for g, k in zip(G, keys))):
            out[n + sum(v for v, t in price), cost] += prod(t for v, t in price)
    need(sum(out.values()) == prod(len(z.options) for z in Z), "counts")
    return dict(
        centre=b["centre"],
        mask=b["mask"],
        named=b["named"],
        primary_holes=sorted(B),
        groups=runs,
        overlap=special,
        prices=[[x, y, t] for (x, y), t in sorted(out.items())],
        samples=sample,
        sha256=digest.hexdigest(),
    )


def census():
    table = []
    D = Counter()
    G = Counter()
    for i, (b, A) in enumerate(bases()):
        if i % 8 == 0:
            print("TWO PHASES AND ARBITRARY CONTEXT", 1 + i, "of 52", flush=True)
        r = trace(b, A)
        for p, e, n in r["prices"]:
            D[p, e] += n * b["named"]
            G[e] += n * b["named"]
        table.append(r)
    n = sum(k["groups"] for k in table)
    z = sum(k["overlap"] * k["named"] for k in table)
    need(n == 17654 and z == 720, "scope")
    need(G == {0: 2920662, 1: 2938188, 2: 1360548, 3: 199704, 4: 8640}, "spectrum")
    return dict(
        replays=n,
        forced_overlap=z,
        prices=[[p, e, m] for (p, e), m in sorted(D.items())],
        marginal=sorted(G.items()),
        records=table,
    )
