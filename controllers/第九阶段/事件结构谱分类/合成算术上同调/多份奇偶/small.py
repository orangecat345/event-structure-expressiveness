"""Small independent audit. Enumerate equivalences, not controllers or circuits.
Every change of a common coordinate must preserve both equality and inequality.
"""

from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import prod
from price import general, need
from math import factorial


def search(B, D, cap, budget=3000000):
    V = sorted(product(*(range(x + 1) for x in B)), key=lambda x: (x.count(0), x))
    M = {}
    pairs = []
    for i, x in enumerate(V):
        row = []
        for j, y in enumerate(V[:i]):
            diff = tuple((k, r, s) for k, (r, s) in enumerate(zip(x, y)) if r != s)
            if len(diff) < 2 or any(min(r, s) > 0 or max(r, s) > D[k] for k, r, s in diff):
                row.append(-1)
                continue
            key = min(diff, tuple((k, s, r) for k, r, s in diff))
            row.append(M.setdefault(key, len(M)))
        pairs.append(row)
    ids = [-1] * len(V)
    instate = [None] * (len(M) + 1)
    instate[-1] = False
    found = Counter()
    nodes = 0

    def walk(i, total):
        nonlocal nodes
        nodes += 1
        if nodes > budget:
            raise ValueError("search budget exhausted")
        if i == len(V):
            found[total] += 1
            return
        forced = None
        denied = set()
        row = pairs[i]
        for j, h in enumerate(row):
            if instate[h] is False:
                denied.add(ids[j])
            if instate[h] is True:
                if forced is not None and forced != ids[j]:
                    return
                forced = ids[j]
        for u in [forced] if forced is not None else range(min(cap, total + 1)):
            if u in denied:
                continue
            new = []
            for j, h in enumerate(row):
                v = u == ids[j]
                if instate[h] is None:
                    new.append(h)
                    instate[h] = v
                elif instate[h] != v:
                    break
            else:
                ids[i] = u
                walk(i + 1, max(total, u + 1))
            for h in new:
                instate[h] = None

    walk(0, 0)
    return dict(cells=len(V), variables=len(M), nodes=nodes, counts=dict(found))


def test():
    L = []
    shapes = [(k, d) for k in range(1, 5) for d in range(k + 1)]
    for n in (1, 2, 3):
        Z = [(b, d) for b, d in shapes if b <= 3 and d <= 2] if n == 3 else shapes
        for cells in combinations_with_replacement(Z, n):
            b, d = zip(*cells)
            cap = general(b, d)[0]
            result = search(b, d, cap)
            need(set(result["counts"]) == {cap}, "failed minimum")
            L.append((b, d, cap, result))
    for b, d, expect in [
        (([1] * 5), ([1] * 5), 1),
        ([2] * 4, [2] * 4, 16),
        ([3, 3, 5], [3, 3, 1], 54),
        ([3, 3, 4], [3, 3, 1], 63),
        ([3, 3, 5], [3, 3, 2], 54),
        ([2, 2, 8], [2, 2, 1], 8),
    ]:
        cap = general(b, d)[0]
        r = search(b, d, cap)
        need(r["counts"] == {cap: expect}, "multiplicity")
        L.append((b, d, cap, r))
    return dict(
        tests=len(L),
        nodes=sum(q["nodes"] for _, _, _, q in L),
        matches=sum(sum(q["counts"].values()) for _, _, _, q in L),
        extra=L[-6:],
    )


if __name__ == "__main__":
    print(test())
