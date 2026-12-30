"""Local forbidden sets and reset reachability. See the proof of the projection
criterion before applying the signatures below to any other interface."""

from lift import loc, mixed, need
from directions import Congruence, L, minimal
from check import maximal_sets
from pathlib import Path
import json


def bases():
    for b in json.loads(
        (Path(__file__).resolve().parent.parent / "两种方向与奇圈" / "verified.json").read_bytes()
    )["extended"]["representatives"]:
        yield b, dict(L.cases(b["centre"]))[b["mask"]]


def reduce_edges(edges):
    H = []
    for e in sorted(set(edges), key=lambda s: (len(s), sorted(s))):
        if not any(f <= e for f in H):
            H.append(e)
    return tuple(H)


class Local:
    def __init__(self, A, X, n, facets):
        self.n = n
        self.A = A
        self.p, self.q, self.h = (mixed(n, t)[1] for t in [1, 2, 3])
        p, q = self.p, self.q

        def noeq(t):
            return not any({p, q} <= g for g in X.solve(t))

        M = {j for j in range(44) if X.individual[j] is not None and not noeq([j])}
        D = {frozenset([j]) for j in M}
        for f in facets:
            for e in minimal(f - M, noeq):
                D.add(frozenset(e))
        self.triggers = D
        self.options = list(loc(A, n))
        self.target = {}
        for i in set().union(*(set(w) for _, _, w in self.options)):
            J, K = [{x ^ t for x in A[i] if x & t} for t in [p, q]]
            need(J == K, "identity-asymmetric double targets")
            if J:
                (g,) = [k for k, h in enumerate(A) if J <= h]
                need(J == A[g], "proper target")
                self.target[i] = g
        for u, v, w in self.options:
            for P, t in [(u, p), (v, q)]:
                need(all(all(not x & t for x in A[k]) for k in P), "single shares a return")
            need(
                all(i not in self.target or self.target[i] in set(u) & set(v) for i in w),
                "forced target",
            )

    def forbidden(self, u, v, w):
        a, b, c = map(frozenset, (u, v, w))
        R = {t for t in (a, b, c) if len(t) > 1}
        for i in c:
            if i in self.target:
                R.update(frozenset([i, j]) for j in (a | b) - {self.target[i]})
        for j in a ^ b:
            R.update(e | {j} for e in self.triggers)
        return frozenset(R)

    def reachable(self, u, v, w):
        if len(w) != 1:
            return False
        if w[0] not in self.target:
            return True
        a, b = map(set, (u, v))
        g = self.target[w[0]]
        return a == b


def details(b, A):
    H = [frozenset(e) for e in b["minimal"]]
    F = maximal_sets(len(A), H)
    X = Congruence(A)
    J = [Local(A, X, n, F) for n in range(3)]
    return H, J, X
