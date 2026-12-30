"""Recover a forbidden family from minimum code counts only.
The decoder sees the calibration h, n, w and the requested prices.
It has no access to the plant, the winning allocation or the edges."""

from itertools import combinations
from collections import Counter
from layered import need, cells, mask, specs, uniform, fingerprint, graphs, triples
from cost import checked, faces


def request(n, w, u):
    k = u.bit_count()
    need(0 <= u < 1 << n, "query")
    t = n - k
    # The public default uses at most one residual singleton per outside
    # name. It also works for the full set, with zero residual slots.
    r = max(1, min(k, w)) * t + 1
    return r, tuple(r - t if u >> v & 1 else 1 for v in range(n))


def invert(n, w, h, u, ask):
    r, b = request(n, w, u)
    paid = ask(r, b) - r * h - sum(b)
    k = u.bit_count()
    need(0 <= paid <= k, "wrong calibration")
    return k - paid


def reconstruct(n, w, h, ask, skip=True):
    G = []
    answers = []
    for size in range(2, min(n, w) + 1):
        for V in combinations(range(n), size):
            u = mask(V)
            if skip and any(u & g == g for g in G):
                continue
            z = invert(n, w, h, u, ask)
            answers.append([u, z])
            if z < size and not any(u & g == g for g in G):
                G.append(u)
    return sorted(G), answers


def example(S):
    n = S["n"]
    w = S["w"]
    h = w * w + 3

    def ask(r, b):
        return checked(S, r, b)["codes"]

    G, Z = reconstruct(n, w, h, ask)
    want = sorted(e for e in S["active"] if not any(g != e and g & e == g for g in S["active"]))
    need(G == want, "decoder")
    T = faces(S)
    full = []
    for u in range(1 << n):
        k = invert(n, w, h, u, ask)
        need(k == max((F & u).bit_count() for F in T), "subset rank")
        full.append(k)
    return dict(minimal=G, probes=Z, rank=full)


def complete(n=5, k=2):
    V = uniform(n, k)
    N = 0
    by = Counter()
    reports = []
    for s in range(1 << len(V)):
        S = specs(n, k, V, [V[i] for i in cells(s)])
        h = k * k + 3

        def ask(r, b):
            nonlocal N
            N += 1
            return checked(S, r, b)["codes"]

        G, Z = reconstruct(n, k, h, ask)
        need(G == list(S["active"]), "uniform decoder")
        by[len(G)] += 1
        reports.append([x for _, x in Z])
    need(len({tuple(x) for x in reports}) == len(reports), "collisions")
    return dict(
        names=n,
        arity=k,
        instances=len(reports),
        probes=N,
        histogram=sorted(by.items()),
        summary=fingerprint(reports),
    )


def sharp(n, k):
    # All subsets up to size k are faces, with at most one k-set
    # missing. Compare the entire vectors of rank replies.
    V = uniform(n, k)
    upper = uniform(n, k + 1)

    def ranks(T):
        F = faces(specs(n, k + 1, V + upper, tuple(T) + upper))
        return [max((x & t).bit_count() for x in F) for t in range(1 << n)]

    R = ranks([])
    for A in V:
        B = ranks([A])
        need([i for i, (x, y) in enumerate(zip(R, B)) if x != y] == [A], "adaptive bound")
    return dict(n=n, k=k, required=len(V))


if __name__ == "__main__":
    import json

    for S in graphs() + triples():
        print(json.dumps(example(S)))
