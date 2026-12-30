"""Fixed support products with a strongly connected visible context."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "九个提前登记点"))
from lift import need
from constraints import bases, details
from sources import choices, clauses
from last import paths

sys.path.insert(0, str(ROOT.parent / "九个提前登记点"))
from machine import make, full, theory


def signature(z, opt):
    u, v, w = opt
    if set(u) == set(v) or not all(t in z.target for t in w):
        return None
    need(len(w) == 1 and len(set(u) & set(v)) == 1, "tie shape")
    return opt


def local_holes(z, opt):
    if not signature(z, opt):
        return []
    u, v, w = opt
    x = 263 + 3 * z.n
    return [(x, j) for j in set(u) - set(v)] + [(x + 1, j) for j in set(v) - set(u)]


def bucket(A):
    _, I = clauses(A)
    O, _, _ = choices(A)
    need(all(len(O[x]) == 2 for x, j in I), "unsaturated demand")
    D = {}
    for x, j in I:
        L = []
        for t in paths(A, x, j, 4):
            if t[0][0] >= 8 or any(S >= A[i] for k, i, S in t[:-1]):
                continue
            need(len({i for k, i, S in t[:-1]}) == len(t) - 1, "repeated owner on arm")
            if t not in L:
                L.append(t)
        D[x, j] = L
    return D


def basepaths(A):
    D = bucket(A)
    return {
        v: sorted(
            {(tuple((i, t) for k, i, t in path[:-1]), path[-1][0], j) for path in L},
            key=lambda w: (len(w[0]), [(i, sorted(s)) for i, s in w[0]], w[1]),
        )
        for v, L in D.items()
        for x, j in [v]
    }


def mixedpaths(z, opt, A):
    V = {}
    for w, j in local_holes(z, opt):
        b = w == 263 + 3 * z.n
        x = z.p if b else z.q
        h = next(i for i, g in enumerate(A) if x in g)
        y = opt[2][0]
        u = 263 + 3 * z.n + 2
        V[w, j] = [
            (((h, frozenset({x})),), 8 + z.n, j),
            (((y, frozenset({u})),), (z.q if b else z.p).bit_length() - 1, j),
        ]
    return V
