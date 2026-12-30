"""Explicit routes and private tag certificates, and a second check
on each concrete full-domain completion."""

from collections import defaultdict, Counter
from itertools import product, combinations
from functools import lru_cache
import labelled as L
from centre import OCC, records, need, agrees, targets, name, parse
import shadow


def build(h, F):
    B = [OCC[t] for t in h]
    n = len(B)
    alt = {
        i
        for i, j in product(range(n), repeat=2)
        if i != j and all(agrees(x, y) for x in B[i] for y in B[j])
    }
    # If the same maximal support is transported by any common word,
    # every two surviving images still share some face.
    edges = defaultdict(set)
    for g in F:
        for v in [g, *targets(g)]:
            for x, y in combinations(v, 2):
                edges[x].add(y)
                edges[y].add(x)
    trigger = {
        (x, y): z
        for x in sorted(edges)
        for y in sorted(edges[x])
        for z in sorted(edges[x])
        if not agrees(y, z)
    }

    @lru_cache(None)
    def route(x, y):
        d = x & y
        while True:
            for u, v in [(x, y), (y, x)]:
                a = u ^ d
                b = v ^ d
                if (a, b) in trigger:
                    return [u, v, d, a, b, trigger[a, b]]
            if d == 0:
                return None
            d = (d - 1) & x & y

    def private(x, t):
        return all(any(not agrees(x, y) for y in g) for g in B if g != t)

    result = []
    for i, t in enumerate(B):
        if i in alt:
            continue
        routes = [route(x, y) for x, y in combinations(t, 2) if route(x, y)]
        if not routes:
            continue
        free = [x for x in t if private(x, t)]
        choices = max(
            (
                q
                for r in range(len(free) + 1)
                for q in combinations(free, r)
                if all(route(x, y) for x, y in combinations(q, 2))
            ),
            key=len,
        )
        result.append(
            dict(
                block=name(h[i]),
                route=routes[0],
                points=choices,
                apart=[route(x, y) for x, y in combinations(choices, 2)],
            )
        )
    return dict(nonisolated=[name(h[j]) for j in sorted(alt)], active=result)


def check_one(h, A, R):
    # Direct named masks, without using the discovery table of trigger pairs.
    lookup = {name(t): i for i, t in enumerate(h)}
    V = shadow.OK

    def close(i, j):
        return all(A[j] <= V[x] for x in A[i])

    def edge(x, y):
        return any(x in t and y in t for t in A)

    def route(w, i):
        x, y, d, a, b, c = w
        need(x in A[i] and y in A[i] and d & x & y == d and x - d == a and y - d == b, "invalid word")
        need(edge(a, b) and edge(a, c) and c not in V[b], "missing fork")

    pruned = {lookup[key] for key in R["nonisolated"]}
    full = set(range(44))
    for i in full - pruned:
        need(all(not close(i, j) for j in full - {i}), "nonisolated")
    active = set()
    pts = set()
    for row in R["active"]:
        i = lookup[row["block"]]
        need(i not in pruned | active, "nonisolated route")
        active.add(i)
        route(row["route"], i)
        for x in row["points"]:
            need(x in A[i] and x not in pts and all(not A[j] <= V[x] for j in full - {i}), "private")
            pts.add(x)
        need(
            {frozenset(w[:2]) for w in row["apart"]}
            == set(map(frozenset, combinations(row["points"], 2))),
            "tag separation",
        )
        for w in row["apart"]:
            route(w, i)
    if len(active) < 8:
        # In the exceptional chart the three first supports and two last
        # have opposite phases. These specific routes all hit a pivot shared
        # by the two named full faces, regardless of the free off-chart bits.
        import anchors

        sides = [[lookup[name(t)] for t in s] for s in anchors.A]
        need(active == set(sum(sides, [])) and len(pts) == 6, "special chart")
        for r in anchors.audit()["routes"]:
            s = r["side"]
            i = lookup[r["block"]]
            x, y = r["start"]
            u, v = r["end"]
            other = r["other"]
            j = sides[s][0]
            k = sides[1 - s][0]
            need(i in sides[s] and {u, v} <= A[j] and {u, other} <= A[k], "alignment")
            route([x, y, r["remove"], u, v, other], i)
        need(
            [sum(len(r["points"]) for r in R["active"] if lookup[r["block"]] in s) for s in sides]
            == [3, 3],
            "unequal private sides",
        )
    return len(pruned), len(active), len(pts)


def audit():
    ans = {}
    for i, h, F, S in L.Bgroup():
        R = build(h, list(map(sorted, F)))
        seen = Counter()
        for _, A in L.cases(i):
            seen[check_one(h, A, R)] += 1
        need(len(seen) == 1, "route not uniform")
        ((e, d, k),) = seen
        need(e <= 3 and d >= 5 and k >= 6 and (d == 5 and i == 556 or d >= 8), "price assumptions")
        ans[i] = dict(summary=[e, d, k], variants=sum(seen.values()), witnesses=R)
    return ans


def bounds():
    out = []
    for t in range(5, 40):
        lower = 2598 + t
        others = 48 - t
        need(lower < 2686, "retention bound")
        prices = [
            40 * lower + 3 * 2500 + 8 * 2704 + 6 * 4 * others,
            43 * lower + 3 * 2500 + 5 * 2704 + 3 * 10 * others,
            40 * lower + 10 * 2704 + (7 * 5 + 2) * (2 * 48 - 2 * 5),
        ]
        out.append(prices)
    minima = list(map(min, zip(*out)))
    need(minima == [134284, 134239, 134342], "three ledgers")
    more = 41 * 2603 + 11 * 2500
    need(more == 134223 > 134056 and min(minima) > 134056, "threshold")
    return dict(small=minima, large=more)


if __name__ == "__main__":
    print([(i, x["summary"]) for i, x in audit().items()], bounds())
