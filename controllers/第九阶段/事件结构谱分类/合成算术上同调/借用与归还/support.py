"""Second audit of the six-vertex census by minimal positive supports.
No simplex pivots here. Use exact linear systems and explicit integral
combinations/modular witnesses for the orders of marked cokernel classes."""

from six_vertices import names, parse, triples, need, signed
from itertools import combinations, product, combinations_with_replacement, permutations
from fractions import Fraction as R
from collections import Counter
from functools import lru_cache


def units(U):
    # Solve Mx=1 by fraction-free elimination. A dependent set cannot
    # be a minimal support of a nonnegative solution.
    d = len(U)
    A = [[int(f >> i & 1) for f in U] + [1] for i in range(6)]
    for j in range(d):
        p = next((r for r in range(j, 6) if A[r][j]), None)
        if p is None:
            return None
        A[j], A[p] = A[p], A[j]
        for i in range(j + 1, 6):
            if A[i][j]:
                A[i] = [v * A[j][j] - w * A[i][j] for v, w in zip(A[i], A[j])]
    if any(r[-1] for r in A[d:]):
        return None
    x = [R(0)] * d
    for i in reversed(range(d)):
        x[i] = (R(A[i][-1]) - sum(A[i][j] * x[j] for j in range(i + 1, d))) / A[i][i]
        if x[i] <= 0:
            return None
    need(all(sum(x[j] for j, u in enumerate(U) if (u >> i) & 1) == 1 for i in range(6)), "linear solve")
    return tuple(x)


def primitive():
    out = {}
    for n in range(1, 7):
        for U in combinations(sorted(triples), n):
            if any(63 ^ e in U for e in U):
                continue
            z = units(U)
            if z:
                out[U] = z
    return out


def lower(U, q):
    if q == 1:
        return None
    # The exceptional order-three class needs a modulus of nine.
    for m in range(q, 10, q):
        # Eliminate one coordinate with a triangle equation.
        for a in product(range(m), repeat=5):
            e = next((e for e in U if e & 32), None)
            if e is None:
                continue
            v = a + ((-sum(a[i] for i in range(5) if e >> i & 1)) % m,)
            if sum(v) % (m // q) or sum(v) % m == 0:
                continue
            if not any(sum(v[i] for i in range(6) if e >> i & 1) % m for e in U):
                return [m, v]
    raise AssertionError("no modular lower certificate")


def upper(U, q):
    V = [sum(23**i for i in range(6) if e >> i & 1) for e in U]
    target = q * sum(23**i for i in range(6))
    for neg in range(4):
        S = {sum(V[j] for j in B): B for B in combinations_with_replacement(range(len(U)), neg)}
        for A in combinations_with_replacement(range(len(U)), neg + 2 * q):
            w = sum(V[j] for j in A) - target
            if w in S:
                B = S[w]
                a = [A.count(j) - B.count(j) for j in range(len(U))]
                need(all(sum(x for x, e in zip(a, U) if e >> i & 1) == q for i in range(6)), "upper")
                return a
    raise AssertionError("no signed upper certificate")


@lru_cache(None)
def certify(U):
    q = signed(6, U)
    need(q in (1, 2, 3), "unknown order")
    return dict(order=q, upper=upper(U, q), lower=lower(U, q))


def second(records):
    B = primitive()
    allgood = set()
    for T in B:
        L = [(None, e, 63 ^ e) for e in triples if e & 1 and e not in T and (63 ^ e) not in T]
        for x in product(*L):
            allgood.add(tuple(sorted(T + tuple(filter(None, x)))))
    N = len(allgood)
    freq = Counter()
    table = []
    for rec in records:
        U = parse(" ".join(rec["faces"]))
        w = rec["orbit"]
        L = [x for x in B if set(x) <= set(U)]
        J = tuple(sorted(set(e for x in L for e in x)))
        q = certify(U)
        p = certify(J)
        need(q["order"] == rec["signed_order"], "order mismatch")
        freq[(q["order"], p["order"])] += w
        table.append(dict(faces=names(U), available=names(J), bases=len(L), ordinary=q, usable=p))
        # Independently check the labelled family, including orbit sizes.
        orb = set()
        for sig in permutations(range(6)):
            orb.add(tuple(sorted(sum(1 << sig[i] for i in range(6) if e >> i & 1) for e in U)))
        need(len(orb) == w and orb <= allgood, "family mismatch")
        allgood -= orb
    need(not allgood, "missed family")
    return dict(
        eligible=N,
        minimum_support=sorted(Counter(map(len, B)).items()),
        transition=sorted((a, b, c) for (a, b), c in freq.items()),
        table=table,
    )


if __name__ == "__main__":
    from six_vertices import enumerate_six
    import json

    W = second(enumerate_six()["records"])
    W.pop("table")
    print(json.dumps(W))
