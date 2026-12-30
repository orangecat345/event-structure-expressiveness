"""Print the complete finite census, including certificates for all 52 orbits."""

from check import *
from deduce import cases
import json


def test_two(G, high):
    C, o = coloring(G)
    if o is not None:
        return dict(cycle=o)
    isolated = {j for j, g in enumerate(G) if not g}
    marked = sorted(isolated & set().union(*high))
    n = 0
    good = 0
    for v in sides(C):
        for bits in product((0, 1), repeat=len(marked)):
            U = v | {j for j, t in zip(marked, bits) if t}
            n += 1
            if not any(set(e) <= U or set(e).isdisjoint(U) for e in high):
                good += 1
    need(good > 0, "graph passes without a valid assignment")
    free = len(isolated) - len(marked)
    return dict(
        components=[[sorted(x), sorted(y)] for x, y in C],
        isolated=len(isolated),
        marked=marked,
        proper=n << free,
        feasible=good << free,
        small=[good, n],
    )


def single(A):
    X = Congruence(A)
    unary, E, W, faces, high = analyses(X)
    bad = (
        [(j,) for j in sorted(unary)] + [(j, k) for j in sorted(E) for k in sorted(E[j]) if j < k] + high
    )
    M, sizes = certify(X, bad)
    t = dict(minimal=bad, facets=len(M), sizes=sizes)
    if unary:
        t.update(directions=None)
    else:
        G = [E[j] for j in range(len(A))]
        c = len(W)
        sol = paint(X, G, c)
        need(sol is not None and sorted(sum(sol, [])) == list(range(len(A))), "no full assignment")
        need(all(y in G[x] for x, y in combinations(W, 2)), "lower bound not a clique")
        blocks = [check(A, U, direct(A, U)) for U in sol]
        t.update(directions=c, assignment=sol, labels=blocks, clique=sorted(W), binary=test_two(G, high))
    return t


def all_cases():
    hist = Counter()
    orbits = Counter()
    scores = []
    p = 0
    g = 0
    h = 0
    for i, m, A, z, j in grouped():
        t = single(A)
        d = str(t["directions"])
        hist[d] += len(z)
        orbits[d] += 1
        if any(len(s) > 2 for s in t["minimal"]):
            need(
                (i, m) in [(541, 65), (541, 73), (541, 105)]
                and [s for s in t["minimal"] if len(s) > 2] == [(28, 32, 37), (28, 35, 37)],
                "unexpected higher conditions",
            )
            h += len(z)
        if d == "2":
            a, b = t["binary"]["small"]
            if a < b:
                need((i, m) == (541, 65) and a * 8 == b * 5, "wrong binary exception")
                g += len(z)
        p += t["facets"]
        scores.append(dict(centre=i, mask=m, named=len(z), anchors=j, **t))
    need(
        hist == {"2": 507, "3": 354, "4": 120, "None": 3} and g == 12 and h == 48,
        "unexpected distribution",
    )
    return dict(
        directions=hist,
        orbits=orbits,
        higher=h,
        binary_exceptions=g,
        positive=p,
        negative=sum(len(t["minimal"]) for t in scores),
        representatives=scores,
    )


def short():
    return dict(physical=machine(), derivations=[proofs(z) for z in cases()])


if __name__ == "__main__":
    print(json.dumps(dict(short=short(), data=all_cases()), indent=2))
