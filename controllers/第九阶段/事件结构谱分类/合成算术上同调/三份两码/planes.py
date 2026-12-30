"""Local finite checks for the triple-plane estimates. No SAT solver required."""

import sys
from pathlib import Path
from collections import Counter
from itertools import combinations, product

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "真实分叉"))
import cones as c
import partners as t, packing as a
from cones import (
    need,
    G,
    U,
    BITS,
    FORKS,
    AIDS,
    TERMS,
    impossible,
    phys,
    separate,
    phase,
    via_anchor,
    vec,
    layout,
    ALL,
    E,
    flags,
)


def tags():
    T = a.selector(0)
    Y = a.active(0)
    blocks = list(Y.values()) + a.ordinary(0)
    D = {
        s: [x for u, x in T if u == s and any(x in h for (i, v), h in Y.items() if v != s)] for s in BITS
    }
    need(len(blocks) == 50 and all(separate(h, k) for h, k in combinations(blocks, 2)), "uniform blocks")
    found = []
    for s in BITS:
        need(len(set(D[s])) == len(D[s]) == 8, "private count")
        for (i, v), h in Y.items():
            need(v == t.side[i], "chart orientation")
            pts = sorted(set(h) & set(D[s]))
            if s == v:
                need(not pts, "wrong phase")
                continue
            need(len(pts) == 1 + (i not in TERMS), "wrong private selection")
            for x in pts:
                need(
                    x not in FORKS and all(separate((x,), k) for k in blocks if k != h),
                    "shared with other block",
                )
            if len(pts) == 2:
                # Even without a template, these two cannot have direction s.
                need(c.denied(U, s, tuple(pts)), "opposite pair allowed")
            found.append(dict(label=s, block=i, mask=pts))
    counts = Counter()
    cross = []
    for x, y in product(*D.values()):
        if impossible(x, y):
            counts["direct"] += 1
            continue
        for u, v, s in [(x, y, 0), (y, x, 1)]:
            hit = False
            for (z, w), mates in sorted(c.endpoints(0).items()):
                if w != s or u & z != z:
                    continue
                rem = u ^ z
                for p in sorted(mates):
                    if v & rem == rem and impossible(v ^ rem, p):
                        need(via_anchor(0, s, u, v), "route")
                        counts["route"] += 1
                        cross.append([u, v, s, rem, z, p, v ^ rem])
                        hit = True
                        break
                if hit:
                    break
            if hit:
                break
        need(hit, "unresolved cross pair")
    need(sum(counts.values()) == 64, "missed a pair")
    return dict(private=found, rules=counts, cross=cross)


def moving():
    n = 0
    for x in ALL:
        for a0, y in E[x].items():
            d = set()

            def dist(p, q):
                if flags(p) != flags(q):
                    return True
                if (p, q) in d:
                    return False
                d.add((p, q))
                return any(dist(E[p][b], E[q][b]) for b in set(E[p]) & set(E[q]))

            need(dist(x, y), "transition inside a compatible set")
            n += 1
    need(n == 1058, "graph size")
    return n


ORD40 = (
    -7,
    -6,
    -5,
    -4,
    -3,
    -2,
    -1,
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
    63,
    64,
    65,
    69,
    81,
    85,
    93,
    113,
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


def anchors():
    need(len(set(ORD40)) == 40, "point count")
    H = a.active(U)
    need(Counter(v for i, v in H) == {0: 5, 1: 5}, "side multiplicities")
    need(all(separate((x,), h) for h in H.values() for x in ORD40), "row/column collision")
    need(all(impossible(x, y) for x, y in combinations(ORD40, 2)), "packing")
    iso = [(i, 0) for i in range(8)] + [(0, x) for x in (12, 48, 192, 255)]

    def clash(p, q):
        seen = set()
        todo = [(p, q)]
        while todo:
            x, y = todo.pop()
            if flags(x) != flags(y):
                return True
            if (x, y) in seen:
                continue
            seen.add((x, y))
            todo.extend((E[x][u], E[y][u]) for u in set(E[x]) & set(E[y]))
        return False

    need(
        len(set(iso)) == 12 and all(clash(p, q) for p in iso for q in ALL if p != q),
        "full-domain isolates",
    )
    return dict(anchors=ORD40, active=list(H.values()), isolated=iso)


def retained():
    L = {}
    for key, normal, lo, hi, miss, more in (
        ("AAA", 2595, 2704, 2704, 460, 0),
        ("ASB", 2595, 2756, 2779, 340, 0),
        ("ASB-large", 2600, 2756, 2779, 300, 0),
        ("EEB", 2599, 2704, 2756, 340, 144),
        ("EEB-large", 2620, 2704, 2756, 300, 0),
    ):
        v = 40 * normal + 5 * (lo + hi) + 8 * miss + more
        need(v > 2578 * 52, "unresolved case")
        L[key] = dict(ordinary=normal, prices=[lo, hi], miss=miss, extra=more, bound=v)
    return L


def apart(x, y):
    todo = [(x, y)]
    seen = set()
    while todo:
        p, q = todo.pop()
        if flags(p) != flags(q):
            return True
        if (p, q) not in seen:
            seen.add((p, q))
            todo.extend((E[p][u], E[q][u]) for u in set(E[p]) & set(E[q]))
    return False


def dual():
    out = {}
    for i in (31, 33):
        s = t.side[i]
        A = {x for h in c.family(i) for x in h}
        need(any(A <= set(h) for h in c.close(0, s)), "dual set not forced")
        H = [(0, x) for x in sorted(A)]
        need(all(y in H or any(apart(x, y) for x in H) for y in ALL), "dual extension")

        def words(x):
            for q in sorted(A):
                for z in sorted(FORKS):
                    if z & x != z:
                        continue
                    rem = x ^ z
                    if rem & q == rem and q ^ rem in c.endpoints(0)[z, s]:
                        yield [x, q, rem, z, q ^ rem]

        out[i] = [next(words(x)) for x in sorted(A)]
    lanes = []
    for s in BITS:
        F = [x for d in tags()["private"] if d["label"] == s for x in d["mask"]]
        for x in F:
            j, h = next((i, h) for (i, v), h in a.active(U).items() if x in h and v == 1 - s)
            phrases = [
                (x, u, x ^ z, z, u ^ (x ^ z))
                for u in sorted(h)
                for z in sorted(FORKS)
                if x & z == z and (x ^ z) & u == x ^ z and u ^ (x ^ z) in c.endpoints(0)[z, 1 - s]
            ]
            if phrases:
                lanes.append([s, j, *phrases[0]])
        need(sum(l[0] == s for l in lanes) == 4, "route count")
    return dict(dual=out, routes=lanes)
