"""Recover the distinct named support families. Use closure under *common*
enabled inputs; arbitrary completion on illegal moves would change the problem."""

from collections import defaultdict, deque
from pathlib import Path
import sys

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "全表与共同归还"))

import labelled as L
from collections import Counter
from centre import need
from itertools import product, combinations, permutations


def forms():
    for i in sorted(L.BIDS):
        for m, A in L.cases(i):
            yield i, m, A


def key(A):
    return tuple(sorted(tuple(sorted(g)) for g in A))


def permute(x, p, t):
    y = 0
    for i, j in enumerate(p):
        q = x >> (2 * j) & 3
        if (t >> i & 1) and q in [1, 2]:
            q = 3 - q
        y += q << (2 * i)
    return y


PALL = [[permute(x, (0, *p), t) for x in range(256)] for p in permutations([1, 2, 3]) for t in range(16)]


def orbit(A):
    return {key([{q[x] for x in g} for g in A]) for q in PALL}


def grouped():
    table = {}
    for i, m, A in forms():
        z = orbit(A)
        k = min(z)
        if k not in table:
            table[k] = [i, m, A, z, []]
        table[k][-1].append((i, m))
    distinct = set()
    for k, (i, m, A, z, j) in table.items():
        need(not z & distinct, "orbit intersection")
        distinct.update(z)
        need(all(not x <= y for x, y in permutations(A, 2)), "not an antichain")
    need(
        len(distinct) == 984 and len(table) == 52 and sum(len(t[-1]) for t in table.values()) == 85,
        "census",
    )
    return list(table.values())


class Congruence:
    def __init__(self, A):
        self.A = A
        self.owners = [set() for _ in range(256)]
        for j, g in enumerate(A):
            for x in g:
                self.owners[x].add(j)
        self.individual = {i: self.extend([a]) for i, a in enumerate(A)}

    def extend(self, groups, trace=None):
        # Keep only nonsingleton classes. Next items are justified identifications.
        C = {}
        todo = deque((frozenset(a), "input") for a in groups if len(a) > 1)
        while todo:
            a, step = todo.popleft()
            if a <= C.get(next(iter(a)), frozenset()):
                continue
            block = a.union(*(C[x] for x in a if x in C))
            if trace is not None:
                trace.append([step, sorted(a), sorted(block)])
            if not set.intersection(*(self.owners[x] for x in block)):
                return None
            for x in block:
                C[x] = block
            for k in range(8):
                b = frozenset(x ^ (1 << k) for x in block if x >> k & 1)
                if len(b) > 1:
                    todo.append((b, [sorted(block), k]))
        return frozenset(C.values())

    def solve(self, P):
        if any(self.individual[j] is None for j in P):
            return None
        return self.extend(w for j in P for w in self.individual[j])


def coloring(G):
    D = []
    X = {}
    paths = {}
    for u, g in enumerate(G):
        if not g or u in X:
            continue
        todo = deque([u])
        X[u] = 0
        paths[u] = [u]
        C = [set(), set()]
        while todo:
            a = todo.popleft()
            s = X[a]
            C[s].add(a)
            for b in sorted(G[a]):
                if b in X and X[b] == s:
                    A = paths[a]
                    B = paths[b]
                    j = 0
                    while j + 1 < min(len(A), len(B)) and A[j + 1] == B[j + 1]:
                        j += 1
                    cycle = A[j:] + B[:j:-1]
                    need(
                        len(cycle) % 2 == 1
                        and all(x in G[y] for x, y in zip(cycle, cycle[1:] + cycle[:1])),
                        "bad cycle",
                    )
                    return None, cycle
                if b not in X:
                    todo.append(b)
                    X[b] = 1 - s
                    paths[b] = paths[a] + [b]
        D.append(C)
    return D, None


def minimal(S, feasible):
    # A failing minimal set M allows a complete recursion by omitting
    # one vertex of M, since no other minimal failing set contains M.
    visited = set()
    E = set()

    def visit(T):
        if T in visited:
            return
        visited.add(T)
        if feasible(T):
            return
        z = set(T)
        for j in sorted(T):
            if not feasible(z - {j}):
                z.discard(j)
        E.add(tuple(sorted(z)))
        for j in sorted(z):
            visit(T - {j})

    visit(frozenset(S))
    return sorted(E)


def sides(C):
    for flip in product([0, 1], repeat=len(C)):
        yield set().union(*(pair[s] for pair, s in zip(C, flip)))


def paint(X, G, q):
    # A successful assignment is sufficient. Rejecting a lower number here does
    # not stand in for a proof; the lower witnesses are edges and odd circuits.
    colors = [set() for _ in range(q)]

    def rec(R, used):
        if not R:
            return list(map(sorted, colors))
        a = max(R, key=lambda x: (sum(bool(G[x] & c) for c in colors), len(G[x]), -x))
        for i in range(min(q, used + 1)):
            if G[a] & colors[i] or X.solve(colors[i] | {a}) is None:
                continue
            colors[i].add(a)
            ans = rec(R - {a}, max(used, i + 1))
            if ans:
                return ans
            colors[i].remove(a)
        return None

    return rec(set(range(len(G))), 0)


def maximal(N):
    # Every candidate can be extended only by vertices adjacent to all selected
    # vertices. Include a pivot or a non-neighbour of that pivot. Do not return
    # a smaller clique when an excluded earlier choice could extend it.
    def visit(t, P, X):
        if not P and not X:
            yield frozenset(t)
            return
        if not P:
            return
        p = max(sorted(P | X), key=lambda j: len(P & N[j]))
        for i in sorted(P - N[p]):
            yield from visit(t + [i], P & N[i], X & N[i])
            P.remove(i)
            X.add(i)

    yield from visit([], set(N), set())


def analyses(X):
    forbidden = {u for u, w in X.individual.items() if w is None}
    v = set(X.individual) - forbidden
    E = {u: set() for u in v}
    for i, j in combinations(sorted(v), 2):
        if X.solve((i, j)) is None:
            E[i].add(j)
            E[j].add(i)
    K = {u: v - w - {u} for u, w in E.items()}
    facets = list(maximal(K))
    high = set()
    for t in facets:
        high.update(minimal(t, lambda w: X.solve(w) is not None))
    return forbidden, E, max(maximal(E), key=len), facets, sorted(high)
