"""Smallest auxiliaries: enumerate all complexes on up to five names.
Negative cases use saturation of incompatible sets and injections only.
For positive cases verify a mapped table, not just the necessary conditions."""

from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from catalyst import need, power
import json


def subsets(S, k=None):
    return (frozenset(t) for i in (range(len(S) + 1) if k is None else [k]) for t in combinations(S, i))


def all_objects(n):
    V = list(range(n))
    L = sorted(subsets(V), key=lambda e: (len(e), sorted(e)))
    F = {x for x in L if len(x) <= 1}

    def go(i):
        if i == len(L):
            yield frozenset(F)
            return
        e = L[i]
        yield from go(i + 1)
        if all(e - {x} in F for x in e):
            F.add(e)
            yield from go(i + 1)
            F.remove(e)

    yield from go(n + 1)


def universe(C):
    return sorted({x for e in C for x in e})


def allpairs(C):
    return all(e in C for e in subsets(universe(C), 2))


def separated(A):
    V = universe(A)
    return len(V) > 2 and allpairs(A) and all(any((e | {z}) not in A for z in V) for e in subsets(V, 2))


def maximum(C):
    V = universe(C)
    for r in reversed(range(1, len(V) + 1)):
        M = [e for e in subsets(V, r) if all(b not in C for b in subsets(sorted(e), 2))]
        if M:
            return M
    raise AssertionError("empty")


def iso(A, B):
    V = universe(A)
    if len(A) != len(B) or len(V) != len(universe(B)):
        return None
    for w in permutations(universe(B)):
        f = dict(zip(V, w))
        if all(frozenset(f[x] for x in F) in B for F in A):
            return f
    return None


def allowed(A, B, words):
    return frozenset(x for x, y in words) in A and frozenset(y for x, y in words) in B


def nr_bad(A, B):
    return sum(not allowed(A, B, t) for t in combinations(product(universe(A), universe(B)), 3))


def check_map(A, C):
    # Identify the one isolated extra vertex. Construct the map using
    # the actual chosen names in C, then pull back all maximal product faces.
    W = universe(C)
    for z in W:
        if not all(frozenset((x, z)) not in C for x in W if x != z):
            continue
        J = {e for e in C if z not in e}
        g = iso(J, A)
        if g is not None:
            break
    else:
        raise AssertionError("no section")
    inv = {v: x for x, v in g.items()}
    V = universe(A)

    def mapping(i, word, c):
        # (0),(1),(2) index 1+A^2+A^2 and A+A+A^3.
        if i == 0:
            return (0, (V[0],), z) if c == z else (1, (g[c],), z)
        if c == z:
            return i - 1, word[:1], inv[word[1]]
        return 2, word + (g[c],), z if i == 1 else inv[V[0]]

    rows = defaultdict(list)
    for i, e in enumerate((0, 2, 2)):
        for w in product(V, repeat=e):
            for c in W:
                rows[mapping(i, w, c)].append((i, w, c))

    def maximal(F):
        return [x for x in F if not any(x < y for y in F)]

    tested = 0
    for i, e in enumerate((1, 1, 3)):
        for faces in product(maximal(A), repeat=e):
            for Z in maximal(C):
                L = [t for w in product(*faces) for c in Z for t in rows.get((i, w, c), ())]
                if L:
                    j = L[0][0]
                    need(all(b == j for b, w, c in L), "cross match")
                    need(frozenset(c for b, w, c in L) in C, "auxiliary face")
                    need(
                        all(frozenset(w[k] for b, w, c in L) in A for k in range(len(L[0][1]))),
                        "word face",
                    )
                tested += 1
    need(sum(map(len, rows.values())) == (1 + 2 * len(V) ** 2) * len(W), "lost name")
    return tested


def filters(A, C):
    M = maximum(C)
    if len(M[0]) == 1:
        return "one", 0
    J = []
    for S in M:
        for y in S:
            L = {x for x in universe(C) if all(x != a and frozenset((x, a)) not in C for a in S - {y})}
            J.append({f for f in C if f <= L})
    n = len(universe(A))
    if max(len(universe(U)) for U in J) < n:
        return "size", 0
    W = next(U for U in J if len(universe(U)) >= n)
    need(allpairs(W) and len(universe(W)) == n, "threshold")
    # For equal cardinality A^2 --> A W the image is a permutation.
    # Count triples in each product independently.
    if nr_bad(A, A) > nr_bad(A, W):
        return "triples", 0
    # One of the small targets must accept W. Composition with the above
    # injection enforces a permutation, check all of these.
    allowed_perm = False
    for p in permutations(universe(A)):
        f = dict(zip(universe(W), p))
        if all(e in W or frozenset(f[x] for x in e) not in A for e in subsets(universe(W))):
            allowed_perm = True
            break
    if not allowed_perm:
        return "no permutation", 0
    return "witness", check_map(A, C)


def verify_tiny():
    T = {i: list(all_objects(i)) for i in range(1, 6)}
    A = [F for n in (3, 4) for F in T[n] if separated(F)]
    cases = []
    for F in A:
        size = len(universe(F))
        calls = 0
        pass_counts = []
        for n in range(1, size + 2):
            freq = Counter()
            for C in T[n]:
                key, extra = filters(F, C)
                freq[key] += 1
                calls += extra
            need(bool(freq["witness"]) == (size + 1 == n), "wrong size")
            pass_counts.append(dict(n=n, groups=dict(freq)))
        cases.append(
            dict(
                triples=sorted(sorted(e) for e in F if len(e) == 3),
                n=size,
                sizes=pass_counts,
                inverses=calls,
            )
        )
    return dict(objects={i: len(v) for i, v in T.items()}, cases=cases)


def matching(n):
    P = power((1, 0, 2), n)
    Q = power((0, 2, 0, 1), n)
    need(sum(P) == sum(Q) == 3**n, "component counts")
    return [(i, sum(P[i:]), sum(Q[i:])) for i in range(len(Q)) if sum(P[i:]) > sum(Q[i:])]


if __name__ == "__main__":
    print(json.dumps(verify_tiny(), sort_keys=True))
