"""Independent finite checks. No functions here infer minimality from a prefix."""

import sys, json
from collections import Counter
from fractions import Fraction as R
from functools import lru_cache
from itertools import permutations, combinations
from math import lcm, ceil
from pathlib import Path
from period import need, analyze, at, masks
from ring import chain

HERE = Path(__file__).resolve().parent
MI = HERE.parent / "借用与归还"
MJ = HERE.parent / "前驱与分数覆盖"
sys.path.insert(0, str(MI))
from derivation import lp, times, simple
from six_vertices import parse, names, signed, pairs


def families(n):
    """All antichains of subsets of size >=2, with absent vertices restored."""
    S = tuple(1 << i for i in range(n))

    def visit(chosen, todo):
        yield tuple(sorted(chosen + tuple(z for z in S if not any(z & f for f in chosen))))
        for j, x in enumerate(todo):
            yield from visit(chosen + (x,), [f for f in todo[j + 1 :] if x & ~f])

    return visit((), [f for f in range(1, 1 << n) if f.bit_count() > 1])


def classes(n):
    allF = set(families(n))
    maps = [
        tuple(sum(1 << sig[i] for i in range(n) if f >> i & 1) for f in range(1 << n))
        for sig in permutations(range(n))
    ]
    while allF:
        F = min(allF)
        W = {tuple(sorted(p[a] for a in F)) for p in maps}
        need(W <= allF, "orbit incomplete")
        allF -= W
        yield F, len(W)


def minimum(F, b):
    """Independently branch on one uncovered name and its possible covering facets."""
    n = max(F).bit_length()
    cover = [[tuple(int((f >> j) & 1) for j in range(n)) for f in F if (f >> i) & 1] for i in range(n)]

    @lru_cache(None)
    def solve(d):
        if not any(d):
            return 0
        i = max(range(n), key=lambda j: (d[j], -len(cover[j])))
        return 1 + min(solve(tuple(max(0, x - y) for x, y in zip(d, v))) for v in cover[i])

    return solve((b,) * n)


def core(free, zero, n):
    """Independent order using determinants on the full untrimmed vertex set.
    Surplus columns may be multiplied by -1 without changing the lattice."""
    return signed(n, tuple(free) + tuple(1 << i for i in zero))


def replay(A):
    g = A["period"]
    F = A["facets"]
    n = A["vertices"]
    need(R(A["fractional"]) == lp(F)[0], "LP of facets")
    need(core(A["active"], A["zero"], n) == g, "determinantal divisor")
    if "offsets" in A:
        q = A["seed"][0]
        for i in range(q):
            b = A["sufficient_from"] + i + q * (10**30)
            cost, X = at(A, b)
            need(
                sum(X) == cost
                and all(sum(x for x, f in zip(X, F) if f >> j & 1) >= b for j in range(n)),
                "large demand",
            )


def compact(A):
    return {
        k: A[k]
        for k in ("facets", "fractional", "active", "zero", "period", "offsets", "sufficient_from")
        if k in A
    }


def survey():
    result = []
    for n in range(1, 6):
        stats = Counter()
        reps = 0
        count = 0
        starts = Counter()
        points = 0
        for F, w in classes(n):
            A = analyze(F)
            replay(A)
            g = A["period"]
            q = A["seed"][0]
            t = R(A["fractional"])
            price = [R(x) for x in A["offsets"]]
            need(
                g == t.denominator and all(minimum(F, b) == ceil(b * t) for b in range(1, g + 1)),
                "small rounding",
            )
            count += w
            reps += 1
            stats[(str(t), g)] += w
            # Once an optimal value hits the charge in a q-class it stays there.
            # Test one complete block, and extend if a transient was detected.
            start = 0
            for r in range(q):
                b = r
                while True:
                    points += 1
                    m = minimum(F, b)
                    v = b * t + price[b % g]
                    need(m >= v, "offset oversized")
                    if m == v:
                        break
                    need(b < A["sufficient_from"], "padding missed")
                    start = max(start, b + 1)
                    b += q
            starts[start] += w
        need(count == [0, 1, 2, 9, 114, 6894][n] and starts == {0: count}, "small inventory")
        result.append(
            dict(
                n=n,
                objects=count,
                orbits=reps,
                tested=points,
                prices=[[*k, v] for k, v in sorted(stats.items())],
                starts=sorted(starts.items()),
            )
        )
    return result


def six():
    old = json.loads((MI / "verified.json").read_bytes())["extended"]
    byfaces = {tuple(x["faces"]): x for x in old["usable"]["table"]}
    groups = Counter()
    table = []
    for rec in old["six"]["records"]:
        a = byfaces[tuple(rec["faces"])]
        F = masks(pairs + parse(" ".join(rec["faces"])))
        A = analyze(F)
        replay(A)
        g = A["period"]
        need(
            g == a["usable"]["order"] and names(A["active"]) == a["available"] and not A["zero"],
            "inconsistent support",
        )
        bvals = tuple(minimum(F, b) - 2 * b for b in range(1, 5))
        groups[g, bvals] += rec["orbit"]
        table.append(
            dict(orbit=rec["orbit"], g=g, raw=a["ordinary"]["order"], errors=bvals, faces=rec["faces"])
        )
    return dict(groups=[[*k, v] for k, v in sorted(groups.items())], classes=table)


def coproduct(F, G):
    return tuple(sorted(tuple(F) + tuple(x << max(F).bit_length() for x in G)))


def cone(F):
    return tuple(sorted(x | (1 << max(F).bit_length()) for x in F))


def products():
    family = [
        (1,),
        (3, 6),
        (3, 5, 6),
        (3, 6, 12, 17, 24),
        (3, 4),
        simple(4, 3),
        cone((3, 5, 6)),
        chain(2)[1],
    ]
    solved = [analyze(X, False) for X in family]
    table = []
    for i, U in enumerate(family):
        a = solved[i]
        for j, V in enumerate(family[i:], i):
            b = solved[j]
            T = analyze(times(U, V), False)
            J = analyze(coproduct(U, V), False)
            replay(T)
            replay(J)
            g = a["period"]
            h = b["period"]
            need(T["period"] == g * h and J["period"] == lcm(g, h), "laws")
            need(
                len(T["zero"])
                == a["vertices"] * b["vertices"]
                - (a["vertices"] - len(a["zero"])) * (b["vertices"] - len(b["zero"])),
                "product core",
            )
            need(masks(T["active"]) == masks(times(a["active"], b["active"])), "active facets")
            table.append([i, j, g, h, T["period"], J["period"], len(T["zero"])])
    return dict(inputs=list(map(compact, solved)), rows=table)


def square_list(b):
    """An explicit list of counts for the four-by-four example."""
    q, r = divmod(b, 4)
    X = [[q] * 4 for i in range(4)]
    if r == 1:
        X[0][0] += 1
        for i in range(1, 4):
            for j in range(1, 4):
                X[i][j] += int(i != j)
    elif r == 2:
        X[0][0] += 1
        for i in range(1, 4):
            for j in range(1, 4):
                X[i][j] += 1
    elif r == 3:
        X = [[q + int(bool(i or j)) for j in range(4)] for i in range(4)]
    cost = sum(map(sum, X))
    P = list(combinations(range(4), 2))
    need(
        cost == 4 * b + [0, 3, 2, 3][r]
        and min(sum(X[i][j] for i in A for j in B) for A in P for B in P) == b,
        "matrix",
    )
    return dict(b=b, count=cost, matrix=X)


def by_row(b, n):
    """Independent exhaustive exclusion of a price n, up to row permutations.
    Enumerate sorted row sums, then the actual four cells of each row."""

    @lru_cache(None)
    def rows(s):
        return [
            (a, c, d, s - a - c - d)
            for a in range(s + 1)
            for c in range(s - a + 1)
            for d in range(s - a - c + 1)
        ]

    @lru_cache(None)
    def fits(x, y):
        u = sorted(a + c for a, c in zip(x, y))
        return u[0] + u[1] >= b

    tested = [0] * 5

    def search(A, v, sizes):
        tested[len(A)] += 1
        if len(A) == 4:
            return True
        for y in rows(sizes[len(A)]):
            if A and sum(A[-1]) == sum(y) and y < A[-1]:
                continue
            if not A and tuple(sorted(y)) != y:
                continue
            if all(fits(x, y) for x in A) and search(A + (y,), v - sum(y), sizes):
                return True
        return False

    possible = []
    for x in range(n // 4 + 1):
        for y in range(x, (n - x) // 3 + 1):
            # Necessary by summing two disjoint column pairs.
            if x + y < 2 * b:
                continue
            for z in range(y, (n - x - y) // 2 + 1):
                sizes = (x, y, z, n - x - y - z)
                possible.append(sizes)
                need(not search((), n, sizes), "short cover")
    return dict(b=b, total=n, candidates=possible, prefixes=tested)


def square():
    V, F = chain(2)
    A = analyze(times(F, F), False)
    need(A["period"] == 4 and A["fractional"] == "4", "square period")
    W = [square_list(b) for b in range(1, 13)]
    return dict(covers=W, exclusions=[by_row(x["b"], x["count"] - 1) for x in W[:4]], lp=compact(A))
