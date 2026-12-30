"""Physical tests and routes for the unique surviving minimum projection."""

from itertools import combinations, product
from catalogue import REP, fits, tables, need, parse, name, canon
from certificate import named
import planes
from planes import impossible, separate
from collections import Counter

P = REP[2]
A = [
    list(map(parse, w.split()))
    for w in ["0210/1102 0220/1112/2101 0221/1210/2102", "1102/2021 1202/2121"]
]
O = [h for h in P if h not in A[0] and not any(set(h) & set(a) for a in A[1])]
B = O + A[0] + A[1]
# index = requested side on the other two axes
TAGS = ((115, 205, 119), (28, 213, 29))
PACK = tuple(range(-7, 0)) + (
    0,
    1,
    4,
    5,
    12,
    13,
    16,
    17,
    21,
    48,
    49,
    53,
    61,
    63,
    64,
    65,
    69,
    77,
    81,
    85,
    93,
    113,
    117,
    125,
    127,
    192,
    193,
    207,
    209,
    221,
    223,
    241,
    243,
    245,
    247,
    253,
    255,
)


def block(h, k=0):
    return tuple(named(x, k) for x in h)


def complete(h):
    return {named(x, k) for x in h for k in range(16)}


def audit():
    # These are supports inside the forced global maxima.
    need(len(O) == 39 and len(B) == 44, "support count")
    links = [(name(x), name(y)) for x, y in combinations(B, 2) if fits(x, y)]
    need(links == [("1220", "2012"), ("1220", "2112")], "exceptions")
    need(
        all(fits(a, b) == (not separate(block(a), block(b))) for a, b in combinations(B, 2)),
        "physical edges",
    )
    need(
        len(PACK) == len(set(PACK)) == 44
        and all(impossible(x, y) for x, y in combinations(PACK, 2))
        and all(separate([x], block(h)) for x in PACK for h in A[0] + A[1]),
        "44 points",
    )
    need(
        all(
            len({h for h in B if not separate([x], block(h))}) == 1
            and any(x in block(h) for h in A[1 - s])
            for s, L in enumerate(TAGS)
            for x in L
        ),
        "private ports",
    )
    need(len({next(h for h in P if x in block(h)) for x in TAGS[0]}) == 3, "three P labels")
    need(all(impossible(x, y) for x, y in combinations(TAGS[1], 2)), "three Q labels")
    # In each chart the two forced supports at 1102 form a real fork.
    forks = set()
    for k in range(16):
        low, f = block(A[0][0], k)
        g, high = block(A[1][0], k)
        need(f == g and impossible(low, high), "branch")
        forks.add(f)
    routes = []
    for s, row in enumerate(A):
        for h in row:
            best = []
            for x, y in product(block(h), repeat=2):
                for k in range(16):
                    z = named(parse("1102")[0], k)
                    p = named(parse(("0210", "2021")[s])[0], k)
                    # The opposite partner may be taken in any chart.
                    if x & z == z and y & p == p and x ^ z == y ^ p:
                        best.append([x, y, x ^ z, z, p])
            # If the chosen partner and centre need different chart
            # representatives use the forced whole-class property.
            if not best:
                for x, y in product(block(h), repeat=2):
                    for z, p in product(sorted(forks), sorted(complete(parse(("0210", "2021")[s])))):
                        if x & z == z and y & p == p and x ^ z == y ^ p:
                            best.append([x, y, x ^ z, z, p])
            need(best, "missing forced route")
            x, y, d, z, p = min(best)
            n = next(t for t in sorted(complete(parse(("2021", "0210")[s]))) if impossible(p, t))
            need(z in forks and x ^ d == z and y ^ d == p and x & d == d and y & d == d, "route")
            routes.append(dict(side=s, block=name(h), start=[x, y], remove=d, end=[z, p], other=n))
    return dict(
        ordinary=46, exceptions=links, pack=PACK, private=TAGS, routes=routes, forks=sorted(forks)
    )


def positive():
    # Each table admits at least one lift. The converse is by restriction.
    for h in tables():
        need(len(planes.t.lift(h)) == 52, "wrong lift")
    p, q = [planes.t.lift(planes.t.middle(i)) for i in (0, 1)]
    G = set(p + q)
    H = {t for t in G if not any(t < u for u in G)}
    need(
        canon(planes.t.middle(0)) == P and len(H) == 51 and len(p) == 52 and len(q) == 53,
        "surviving pair",
    )
    base = {x for x in planes.ALL if not x[0] or not x[1]}
    small = [{a & base for a in row} - {frozenset()} for row in (p, q)]
    J = set.union(*small)
    maximal = {a for a in J if not any(a < b for b in J)}
    need([len(s) for s in small] == [52, 53] and len(maximal) == 51, "base pair")
    return dict(lifts=33, pair=[len(p), len(q)], maximal=len(H), base_maximal=len(maximal))


if __name__ == "__main__":
    print(audit(), positive())
