"""Lower-bound witnesses. No optimizer in the verifier."""

from cones import *
import json

# Opaque masks. 0 means the empty pending set with no registrations.
# -1 through -7 denote the seven empty pending sets with nonempty registrations.
O = (
    0,
    4,
    12,
    15,
    16,
    48,
    49,
    63,
    64,
    127,
    138,
    160,
    162,
    168,
    170,
    172,
    176,
    178,
    190,
    192,
    193,
    195,
    207,
    223,
    224,
    226,
    238,
    242,
    243,
    246,
    247,
    250,
    251,
    254,
    255,
) + tuple(range(-7, 0))
PRIVATE = {
    20: (121, 117, 64),
    23: (59, 55, 1),
    24: (217, 213, 16),
    25: (203, 199, 1),
    31: (123, 119, 65),
    33: (219, 215, 17),
}
COMMON = {19: 76, 20: 204, 21: 28, 23: 77, 24: 60, 25: 29, 28: 115, 29: 211, 31: 205, 33: 61}
PURE = (
    0,
    1,
    3,
    4,
    5,
    12,
    13,
    16,
    17,
    19,
    20,
    21,
    27,
    28,
    29,
    48,
    49,
    51,
    52,
    53,
    55,
    57,
    59,
    60,
    61,
    63,
    64,
    65,
    115,
    123,
    127,
    182,
    183,
    190,
    192,
    199,
    207,
    215,
    223,
    230,
    238,
    242,
    243,
    246,
    247,
    248,
    250,
    251,
    252,
    254,
    255,
)


def swapa(x):
    return (x & ~12) | ((x & 4) << 1) | ((x & 8) >> 1)


def active(p):
    if p == U:
        return {(i, phase(phys(G[i], 0), p)): phys(G[i], 0) for i in AIDS}
    return {
        (i, s): tuple(sorted({x for h in family(i) if phase(h, V) == s for x in h}))
        for i, s in product(AIDS, BITS)
    }


def ordinary(p):
    return (
        [phys(G[i], 0) for i in OIDS]
        + ([] if p == U else [phys(G[i], 2) for i in (30, 37)])
        + list(SEVEN)
    )


def selector(p):
    if p == U:
        Y = active(U)
        pts = [next(y for y in g if all(separate((y,), h) for h in Y.values())) for g in ordinary(U)]
    else:
        pts = O
    T = [(s, x) for s in BITS for x in pts]
    for s in BITS:
        T.extend((s, COMMON[i]) for i in AIDS)
        for i, xyz in PRIVATE.items():
            if p == V:
                T.append((s, xyz[1 - s]))
            elif phase(phys(G[i], 0), U) != s:
                T.append((s, next(x for x in xyz[:2] if x in phys(G[i], 0))))
    return tuple(T)


def amount():
    checks = Counter()
    pres = {}
    for s in BITS:
        L = tuple(swapa(x) if s else x for x in PURE)
        need(len(set(L)) == 51, "pure list")
        for x, y in combinations(L, 2):
            need(ban(V, s, x, y), "not pure-separated")
            checks["pure"] += 1
        pres[s] = L
    H = active(V)
    P = {(i, s): v[s] for i, v in PRIVATE.items() for s in BITS}
    for s in BITS:
        F = close(V, s)
        for (i, t), g in H.items():
            if t == s:
                need(any(set(g) <= set(h) for h in F), "whole colored block not forced")
    for x, y in combinations(O, 2):
        need(nonface(x, y), "X ordinary can share")
        checks["distinct_ordinary"] += 1
    for x in O:
        need(all(separate((x,), g) for g in H.values()), "X ordinary / full")
        need(all(nonface(x, y) for y in P.values()), "X ordinary / vertical")
    isolated = [x for x in O if all(x == y or impossible(x, y) for y in O + tuple(P.values()))]
    need(len(O) == 42 and len(isolated) == 20, "isolate count")
    for (i, s), x in P.items():
        mask = PRIVATE[i][2]
        g = H[i, s]
        h = H[i, 1 - s]
        need(x in g and x not in h and x & mask == mask and x ^ mask in FORKS, "private route")
        need((set(moved(g, mask)) - {x ^ mask}) & endpoints(V)[x ^ mask, s], "private endpoint")
        need(denied(V, 1 - s, h + (x,)), "private / opposite group")
        need(any(reaches(x, y) for y in h), "private coalescence")
        for (j, _), k in H.items():
            if i != j:
                need(separate((x,), k), "outside vertical contact")
    for (i, s), (j, t) in combinations(P, 2):
        need(clash(V, 1 - s, P[i, s], 1 - t, P[j, t]), "crossed vertical cells")
    return dict(
        pure=pres,
        ordinary=O,
        isolated=isolated,
        private=P_as_rows(P),
        active_count=len(H),
        checks=checks,
    )


def P_as_rows(P):
    return [[i, s, x, PRIVATE[i][2]] for (i, s), x in P.items()]


def merge_cost(p):
    H = active(p)
    F = ordinary(p)
    all_faces = F + list(H.values())
    need(len(set(all_faces)) == len(all_faces), "repeated representative")
    kind = Counter()
    for g, h in combinations(all_faces, 2):
        if separate(g, h):
            kind["physical"] += 1
        elif set(g) & set(h):
            kind["intersection"] += 1
        else:
            need(any(reaches(x, y) for x in g for y in h), "missing diagonal witness")
            need(
                all(denied(p, s, tuple(sorted(set(g) | set(h)))) for s in BITS),
                "union can share a pure class",
            )
            kind["fork"] += 1
    for (i, s), g in H.items():
        for (j, t), h in H.items():
            if i != j:
                need(separate(g, h), "active groups not separate")
        if p == V:
            need(set(g) & set(H[i, 1 - s]), "missing active overlap")
            need(denied(V, 1 - s, g), "opposite phase contains active block")
        else:
            need(denied(U, 1 - s, g), "opposite uniform class")
    for g, h in combinations(all_faces, 2):
        if set(g) & set(h):
            need(
                all(denied(p, s, tuple(sorted(set(g) | set(h)))) for s in BITS),
                "overlapping faces coalesce",
            )
    return dict(classes=len(all_faces), reasons=kind)


def toll(T, F):
    # Vertex deletion suffices. No maximality test is needed for this local bound.
    tags = [v for v in T if v[1] in F]
    hit = [(a, b) for a, b in combinations(tags, 2) if not clash(U, *a, *b)]
    for k in range(3):
        for D in combinations(tags, k):
            if all(a in D or b in D for a, b in hit):
                return k
    raise AssertionError("more than two at " + str(F))


def horizontal(p):
    H = active(p)
    T = selector(p)
    need(len(set(T)) == len(T) == (106 if p == U else 116), "tag count")
    for (i, s), g in H.items():
        for u, x in T:
            if x in g or separate((x,), g):
                continue
            need(
                p == V
                and i in PRIVATE
                and x == PRIVATE[i][1 - s]
                and u == s
                and any(reaches(x, y) for y in g),
                ("unchecked vertical collision", i, s, u, x),
            )
    hist = Counter()
    if p == U:
        required = {phys(g, 0) for g in G}
        for t in C:
            h = phys(t, 0)
            z = toll(T, h)
            if any(set(h) <= set(u) or set(h) >= set(u) for u in required):
                # A superset of a mandatory block could be charged already.
                # Smaller faces are covered by the same argument.
                need(z == 0, ("mandatory contact", h))
            hist[z] += 1
        for s, x in T:
            if x >= 0:
                continue
            need(all(clash(p, s, x, u, y) for u, y in T if (u, y) != (s, x)), "special point")
    else:
        need(all(clash(p, *a, *b) for a, b in combinations(T, 2)), "nonuniform markers")
    return dict(size=len(T), anchors=T, deletions=hist)


def verify():
    common = amount()
    proofs = {}
    for p in (U, V):
        a = merge_cost(p)
        b = horizontal(p)
        n = a["classes"]
        o = len(common["ordinary"]) * n
        h = 10 * b["size"]
        v = len(active(p)) * 6
        need((o, h, v) == ((2100, 1060, 60) if p == U else (2604, 1160, 120)), "wrong ledger")
        proofs[p] = dict(full=a, rows=b, ledger=[o, h, v], price=o + h + v)
    return dict(common=common, proofs=proofs)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
