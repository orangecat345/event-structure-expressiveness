"""Necessary full-domain incidence propagation plus exact enumeration of the
five restricted chart orbits. No assumption that changing a name is free."""

from centre import OCC, EXT, W, V, records, agrees, named, delete, cat, name, need
from itertools import combinations
from collections import Counter
from cycle import patterns
from operator import and_
from functools import reduce


def bits(v):
    while v:
        t = v & -v
        v -= t
        yield t.bit_length() - 1


BGR = [sum(1 << j for j in range(256) if agrees(i, j)) for i in range(256)]


def propagate(H):
    B = [OCC[h] for h in H]
    n = len(B)
    FS = [sum(1 << x for x in h) for h in B]
    PS = [sum(1 << x for x in EXT[h]) for h in H]
    mov = [1 << i for i in range(8)]
    it = 0
    while True:
        it += 1
        b = (FS.copy(), PS.copy())
        for i in range(n):
            PS[i] &= reduce(and_, (BGR[x] for x in bits(FS[i])), PS[i])
            if FS[i] & ~PS[i]:
                return "clash"
        R = [0] * 256
        T = [0] * 256
        for i in range(n):
            for x in bits(FS[i]):
                R[x] |= 1 << i
            for x in bits(PS[i]):
                T[x] |= 1 << i
        for x, t in enumerate(T):
            if not t:
                return "none"
            r = R[x].bit_count()
            if r > 2:
                return "width"
            if r == 2:
                for i in bits(t & ~R[x]):
                    PS[i] ^= 1 << x
            if t.bit_count() == 1:
                FS[t.bit_length() - 1] |= 1 << x
        # For each i and d, every enabled member of label i must go to the same label.
        for i in range(n):
            V0 = list(bits(FS[i]))
            opt = list(bits(PS[i] & ~FS[i]))
            for u in mov:
                Y = [x ^ u for x in V0 if x & u == u]
                if not Y:
                    continue
                t = reduce(and_, (T[y] for y in Y))
                if not t:
                    return "motion"
                if t.bit_count() == 1:
                    FS[t.bit_length() - 1] |= sum(1 << y for y in Y)
                for x in opt:
                    if x & u == u and t & T[x ^ u] == 0:
                        PS[i] &= ~(1 << x)
        if b == (FS, PS):
            return ([tuple(bits(f)) for f in FS], PS, it)


PATTERNS = [{frozenset(named(x, k) for x in a) for a in p for k in range(16)} for p in patterns()]


def has(F):
    return [i for i, pattern in enumerate(PATTERNS) if all(any(g <= t for t in F) for g in pattern)]


BIDS = {439, 481, 541, 544, 556}


def pack(h):
    return [set(named(x, k) for x in g for k in range(16)) for g in h]


def cert(F):
    O = [set() for _ in range(256)]
    for i, v in enumerate(F):
        for x in v:
            O[x].add(i)
            if len(O[x]) > 2:
                return "width"
    if not all(O):
        return "missing"
    if any(any(not agrees(x, y) for x, y in combinations(v, 2)) for v in F):
        return "clash"
    for i, v in enumerate(F):
        for d in range(8):
            m = 1 << d
            z = [O[x ^ m] for x in v if x & m]
            if z and not set.intersection(*z):
                return "step"
    return "ok"


def genall(F, S):
    slack = [(i, x) for i, (a, b) in enumerate(zip(F, S)) for x in sorted(b - set(a))]
    for m in range(2 ** len(slack)):
        A = list(map(set, F))
        for j in bits(m):
            i, x = slack[j]
            A[i].add(x)
        yield A


def Bgroup():
    for i in sorted(BIDS):
        h = records()[i]
        F0, P0, t = propagate(h)
        F = list(map(set, F0))
        S = [set(bits(x)) for x in P0]
        yield i, h, F, S


def support_details(h, F, S):
    slack = [(i, x) for i, (a, b) in enumerate(zip(F, S)) for x in sorted(b - set(a))]
    wins = []
    losses = Counter()
    for m, A in enumerate(genall(F, S)):
        result = cert(A)
        if result == "ok":
            need(all(z & W == set(OCC[g]) for z, g in zip(A, h)), "chart changed")
            wins.append(m)
        else:
            losses[result] += 1
    return dict(slack=[[name(h[i]), x] for i, x in slack], accepted=wins, failed=losses)


def check_all():
    rejected = Counter()
    kept = []
    restricted = {}
    orbits = Counter()
    choices = Counter()
    for i, h in enumerate(records()):
        if len(h) != 44:
            continue
        out = propagate(h)
        if isinstance(out, str):
            rejected[out] += 1
            continue
        core, U, n = out
        F, S = list(map(set, core)), [set(bits(x)) for x in U]
        A = pack(h)
        # All surviving forms have an actual full realization, namely the
        # count lift. Other realizations on the same chart need not be symmetric.
        need(all(a <= b <= c for a, b, c in zip(F, A, S)) and cert(A) == "ok", "no count witness")
        need(
            all(any(set(delete(g, j)) <= set(k) for k in h) for g in h for j in range(4)),
            "count closure",
        )
        lo, hi = has(F), has(S)
        need(lo == hi and len(lo) <= 1, "pattern ambiguity")
        size = len(cat.orbit(h))
        orbits["all"] += size
        kept.append([i, size, n, len(lo)])
        if lo:
            continue
        orbits["restricted"] += size
        r = support_details(h, F, S)
        restricted[i] = r
        choices[len(r["accepted"])] += 1
    need(
        set(restricted) == BIDS and len(kept) == 56 and orbits == {"all": 276, "restricted": 24},
        "chart types",
    )
    need([len(restricted[i]["accepted"]) for i in sorted(BIDS)] == [4, 1, 39, 28, 13], "realizations")
    need(sum(rejected.values()) == 577, "wrong filtering")
    return dict(excluded=rejected, kept=kept, expanded=orbits, restricted=restricted)


def cases(i):
    need(i in BIDS, "expected restricted centre")
    h = records()[i]
    F, S, _ = propagate(h)
    for m, A in enumerate(genall(list(map(set, F)), [set(bits(g)) for g in S])):
        if cert(A) == "ok":
            yield m, A


if __name__ == "__main__":
    d = check_all()
    print(d["excluded"], d["expanded"])
