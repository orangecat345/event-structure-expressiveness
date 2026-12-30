from pathlib import Path
import sys

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "两种方向与奇圈"))
from directions import need
from itertools import combinations
from cycle import mixed, incompatible, ALL


def sizes(S, d=2):
    return [w for k in range(1, d + 1) for w in combinations(S, k)]


def loc(A, n, twice=2):
    M = [mixed(n, k) for k in [1, 2, 3]]

    def comp(y):
        return tuple(i for i, g in enumerate(A) if all(not incompatible(y, (0, x), 0) for x in g))

    a, b, c = map(comp, M)
    p, q, h = (x[1] for x in M)
    O = [set() for _ in range(256)]
    for i, g in enumerate(A):
        for x in g:
            O[x].add(i)
    need(len(O[p]) == 1 and O[p] == O[q] and len(O[h]) == 1, "ambiguous sources")

    def targ(i, t):
        return {x ^ t for x in A[i] if x & t}

    # bit p present takes double h to q, and bit q present takes it to p
    T = {(i, t): {j for j in u if targ(i, t) <= A[j]} for i in c for t, u in [(p, b), (q, a)]}
    for u in sizes(a, twice):
        for v in sizes(b, twice):
            if not set(u) & set(v):
                continue
            wd = [w for w in c if w not in u + v and T[w, p] & set(v) and T[w, q] & set(u)]
            for w in sizes(wd, twice):
                yield u, v, w
