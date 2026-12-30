"""Find short derivations of impossible identifications. Each leaf is
a chosen support. Every internal step is a common return or transitivity."""

from directions import *
from heapq import heappop, heappush


def pair(a, b):
    return (min(a, b), max(a, b))


def derive(A, S):
    todo = []
    links = defaultdict(set)
    best = {}
    why = {}

    def setcost(e, k, p):
        if e[0] != e[1] and (e not in best or k < best[e]):
            best[e] = k
            why[e] = p
            heappush(todo, (k, e))

    for j in S:
        for x, y in combinations(sorted(A[j]), 2):
            setcost((x, y), 1, ("block", j))

    def result(e):
        out = {}

        def explain(u):
            if u in out:
                return
            for v in why[u][1:]:
                if isinstance(v, tuple):
                    explain(v)
            out[u] = why[u]

        explain(e)
        return [[u, p] for u, p in out.items()]

    while todo:
        k, e = heappop(todo)
        x, y = e
        if k != best[e]:
            continue
        if not any(x in a and y in a for a in A) or any((x in A[j]) != (y in A[j]) for j in S):
            return result(e)
        for b in range(8):
            if (x & y) >> b & 1:
                setcost(pair(x ^ (1 << b), y ^ (1 << b)), k + 1, ("return", b, e))
        for a, b in [e, e[::-1]]:
            for z in sorted(links[a]):
                f = pair(a, z)
                setcost(pair(z, b), k + 1 + best[f], ("join", e, f))
            links[a].add(b)
    return None


def cases():
    for i, m, S in [(541, 65, (28, 32, 37)), (541, 65, (28, 35, 37)), (481, 0, (36,))]:
        A = dict(L.cases(i))[m]
        yield i, m, S, derive(A, S)
