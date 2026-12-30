"""Audit the arithmetic of six names without solving a covering LP.
The 10 choices of complementary triples are the edges of K5.
There are two minimal shapes of an alternating balanced signed support."""

from itertools import combinations, permutations, product
from fractions import Fraction as R
from collections import Counter
from math import gcd
from six_vertices import names, parse, need
import json


# 0 is the special name. Represent an edge on 1..5 by its two bits.
def edge(i, j):
    need(0 < i != j and 0 < j < 6 and i < 6, "edge")
    return (1 << i) + (1 << j)


def letter(x):
    return (x ^ 1) if x & 1 else (x ^ 62)


def sign(x):
    return 1 if x & 1 else -1


def tri(e, s):
    return e + 1 if s == 1 else 62 ^ e


def patterns():
    out = set()
    for a, b, c, d, o in permutations(range(1, 6)):
        for edges in (
            [(a, b, 1), (b, c, -1), (c, d, 1), (d, a, -1)],
            [(o, a, 1), (o, b, 1), (a, b, -1), (o, c, -1), (o, d, -1), (c, d, 1)],
        ):
            for z in (-1, 1):
                t = tuple(sorted(tri(edge(i, j), s * z) for i, j, s in edges))
                need(all(2 * sum(bool(u & (1 << i)) for u in t) == len(t) for i in range(6)), "balance")
                out.add(t)
    need(Counter(map(len, out)) == {4: 30, 6: 30}, "patterns")
    return sorted(out)


def inverse(E):
    n = len(E)
    A = [[R(bool(x & (1 << i))) for x in E] + [R(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        a = next(j for j in range(i, n) if A[j][i])
        A[i], A[a] = A[a], A[i]
        d = A[i][i]
        A[i] = [x / d for x in A[i]]
        for j in range(n):
            if i != j:
                A[j] = [x - A[j][i] * y for x, y in zip(A[j], A[i])]
    return [z[n:] for z in A]


def lower_rows(U, q):
    # At q=2 the row for F is 1/2*(incidence(F)-1/3*ones).
    # At q=3 use the inverse of the unique balanced support.
    L = (
        [[R(int(bool(v & (1 << i))), 2) - R(1, 6) for i in range(6)] for v in U]
        if q == 2
        else inverse(U)
    )
    for j, row in enumerate(L):
        need(sum(row) == R(1, q), "price")
        for i, e in enumerate(U):
            need(sum(x for u, x in enumerate(row) if e >> u & 1) >= int(i == j), "domination")
    return [[str(t) for t in r] for r in L]


def classify(E, L):
    signs = {letter(u): sign(u) for u in E}
    need(len(signs) == len(E) and all(tri(letter(x), sign(x)) == x for x in E), "not oriented")
    V = [c for c in L if set(c) <= set(E)]
    if not V:
        return None
    p = min(map(len, V)) // 2
    if p == 3:
        need(len(E) == 6 and len(V) == 1, "extra edge would give a square")
    active = gcd(*(len(c) // 2 for c in V))
    ordinary = gcd(
        *(
            abs(sum(sign(u) for u in c if signs[letter(u)] > 0))
            for c in L
            if all(letter(u) in signs for u in c)
        )
    )
    return p, active, ordinary, V


def replay(records, support):
    L = patterns()
    totals = Counter()
    for S in product(
        *[(None, tri(e, 1), tri(e, -1)) for e in (edge(i, j) for i, j in combinations(range(1, 6), 2))]
    ):
        E = set(filter(None, S))
        V = [len(t) // 2 for t in L if set(t) <= E]
        if not V:
            continue
        if min(V) == 3:
            need(len(E) == 6, "butterfly isolation")
        totals[min(V), gcd(*V)] += 1
    freq = Counter()
    cert = []
    for z, s in zip(records, support, strict=True):
        E = parse(" ".join(z["faces"]))
        r, q, b, T = classify(E, L)
        need(q == s["usable"]["order"] and b == z["signed_order"] and len(T) == s["bases"], "orders")
        freq[r, q] += z["orbit"]
        U = min(T, key=lambda t: (len(t), t))
        cert.append(dict(triples=names(E), multiplier=r, cover=names(U), rows=lower_rows(E, r)))
    need(totals == freq and sum(totals.values()) == 14282, "census")
    return dict(
        patterns=len(L),
        by_multiplier_and_class=sorted((x, y, z) for (x, y), z in totals.items()),
        rows=cert,
    )


if __name__ == "__main__":
    from six_vertices import enumerate_six
    from support import second

    U = enumerate_six()["records"]
    T = replay(U, second(U)["table"])
    T.pop("rows")
    print(json.dumps(T))
