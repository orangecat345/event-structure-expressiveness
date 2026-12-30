"""Projected suffix certificates for a strongly connected, observable context.
A lower proof considers every grouping of required code occurrences by owner.
An upper proof commits to actual action targets for the extra labels."""

from itertools import product, combinations
from visible import full


def distributions(L, cap):
    # Each arm in L is (sequence of (owner, physical image), last input, target).
    # Partition all intermediate occurrences into <=cap equal-code classes.
    occur = [(v, s, j, k) for j, (w, a, f) in enumerate(L) for k, (v, s) in enumerate(w)]
    owners = []
    S = []
    addr = [[None] * len(w) for w, a, f in L]

    def rec(i):
        if i == len(occur):
            yield tuple(S), tuple(map(tuple, addr))
            return
        v, s, j, k = occur[i]
        for t, u in enumerate(owners):
            if u != v or t in addr[j][:k]:
                continue
            old = S[t]
            S[t] = old | s
            addr[j][k] = t
            yield from rec(i + 1)
            S[t] = old
        if len(S) < cap:
            addr[j][k] = len(S)
            owners.append(v)
            S.append(s)
            yield from rec(i + 1)
            S.pop()
            owners.pop()

    if len(set(v for v, s, j, k in occur)) <= cap:
        yield from rec(0)


def follows(S, a, D):
    return all(full[y][a] in D for y in S if a in full[y])


def shots(H, L, S, idx):
    T = {}
    for links, (_, a, j) in zip(idx, L):
        t = links[-1]
        if T.setdefault((t, a), j) != j or not follows(S[t], a, H[j]):
            return None
    return T


def upper_rows(H, L, raw, S, idx):
    T = shots(H, L, S, idx)
    if T is None:
        return None
    # Connect subsequent private labels, when a base arm is not of length one.
    for id0, (_, _, _) in enumerate(L):
        links = idx[id0]
        for i, (j, k) in enumerate(zip(links, links[1:])):
            u = raw[id0][i + 1][0]
            if T.setdefault((j, u), 51 + k) != 51 + k or not follows(S[j], u, S[k]):
                return None
    for c in product([1, 0], repeat=len(S)):
        if any(a == b and s & t for (a, s), (b, t) in combinations(zip(c, S), 2)):
            continue
        if any(j >= 51 and c[i] != c[j - 51] for (i, k), j in T.items()):
            continue
        return T, c
    return None


def candidates(B, count):
    return [
        w
        for w in product(*[[t for t in choices if len(t[0]) <= count] for choices in B.values()])
        if len({v for t, a, j in w for v, s in t}) <= count
    ]


def check_low(H, B, P, cap):
    # No order / connectivity assumptions on the visible action graph are
    # needed for this obstruction. Physical membership survives projection.
    if cap < 0:
        return None
    W = [q for q in P.values()]
    if not B and not W:
        return ()
    for mix in product(*W):
        for base in candidates(B, cap):
            L = base + mix
            for S, idx in distributions(L, cap):
                if shots(H, L, S, idx) is not None:
                    return S
    return None


def compact(raw):
    # A path sequence retains the actual intermediate actions for construction.
    paths0 = {}
    for d, T in raw.items():
        for p in T:
            paths0[tuple((i, s) for k, i, s in p[:-1]), p[-1][0], p[-1][1]] = p
    return paths0


def opt(H, B, P, R, limit=4):
    # Upper: use shortest base chains first. Lower: no such restriction.
    small = {k: [u for u in v if len(u[0]) == min(len(t[0]) for t in v)] for k, v in B.items()}
    for cost in range(limit + 1):
        for mix in product(*P.values()):
            for base in candidates(small, cost):
                L = base + mix
                for S, idx in distributions(L, cost):
                    T = upper_rows(H, L, [R[t] for t in base], S, idx)
                    if T is not None:
                        return S, *T
    return None
