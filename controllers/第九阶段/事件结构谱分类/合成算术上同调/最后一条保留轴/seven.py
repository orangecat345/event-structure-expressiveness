"""A 51st maximal chart support can merge at most one pair of tag labels."""

from pathlib import Path
import sys
from itertools import product, combinations

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "三份两码"))
import planes as p
from planes import c, need
from front import C, name, named
from collections import Counter


def test():
    L = p.tags()["private"]
    modes = list(p.a.active(0).values()) + p.a.ordinary(0)
    result = []
    for s in p.BITS:
        V = [x for u in L if u["label"] == s for x in u["mask"]]
        need(len(set(V)) == 8, "private")
        home = {x: [i for i, h in enumerate(modes) if not p.separate((x,), h)] for x in V}
        need(all(len(v) == 1 and x in modes[v[0]] for x, v in home.items()), "unique")
        inside = {}
        possible = []
        for x, y in combinations(V, 2):
            if home[x] == home[y]:
                bad = c.unsafe(c.close(p.U, s, [(x, y)]))
                need(bad, "same home opposite")
                inside[str((x, y))] = bad
            if not c.denied(p.U, s, (x, y)):
                possible.append([x, y])
        need(
            not any(
                all(not p.impossible(x, y) for x, y in combinations(t, 2)) for t in combinations(V, 3)
            ),
            "triple",
        )
        checks = []
        for h in C:
            hits = sorted(set(V).intersection(named(x, 0) for x in h))
            need(len(hits) <= 2, "more than two hits")
            if hits in [sorted(t) for t in possible]:
                checks.append(name(h))
        need(len(inside) == 3 and len(possible) == 5, "within and across homes")
        result.append(dict(side=s, points=V, inside=inside, cross=possible, compatible_additions=checks))
    A, B = [set(row["points"]) for row in result]
    need(not A & B and all(len(h) <= 3 for h in C), "two different losses")
    both = []
    for h in C:
        x = set(named(t, 0) for t in h)
        if len(x & A) >= 2 and len(x & B) >= 2:
            both.append(name(h))
    need(not both, "two hits on each side")
    return result


def best(r):
    # First retain 45 isolated members. New global maxima can touch
    # at most r-48 of that family each.
    safe = 45 - (r - 51) * (r - 48)
    low = 2 if r == 51 else 1
    pp = []
    for a, b in product(range(low, r - 12 - low + 1), repeat=2):
        if a + b + 12 > r:
            continue
        for i, j in product(range(a + 1), range(b + 1)):
            if i + j + r - a - b < safe:
                continue
            v = max(low, i) + max(low, j)
            o = max(12, safe - i - j)
            need(o + v >= safe and v >= 2 * low, "accounting")
            pp.append((v, o))
    hull = sorted(set(pp))
    return dict(
        r=r,
        safe=safe,
        profiles=len(pp),
        hull=[
            (v, o) for v, o in hull if not any(x <= v and y <= o and (x, y) != (v, o) for x, y in hull)
        ],
    )


def bills():
    H = {r: best(r) for r in (51, 52, 53)}
    rows = []
    for r, t in product(H, repeat=2):
        score = min(v * p + w * o for (v, o), (w, p) in product(H[r]["hull"], H[t]["hull"]))
        for mask in range(4):
            if mask & 1 and r > 51 or mask & 2 and t > 51:
                continue
            L = 2650 if max(r, t) == 53 else 2641 if max(r, t) == 52 else 2617 if mask else 2595
            pure = 5614 if r == t == 51 and mask == 0 else 5511
            joint = min(
                7 * (v * p + w * o) + (2 if r == 51 else 1) * p + (2 if t == 51 else 1) * o
                for (v, o), (w, p) in product(H[r]["hull"], H[t]["hull"])
            )
            extra = joint - 7 * score
            total = 40 * L + 5 * pure + 7 * score + extra
            rows.append([r, t, mask, L, pure, score, extra, total])
    need(min(row[-1] for row in rows) == 134330 and min(row[5] for row in rows) == 132, "bill")
    return dict(axes=list(H.values()), cases=rows)


if __name__ == "__main__":
    print(test(), bills()["cases"])
