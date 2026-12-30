"""Three-fork exclusion using exposed planes and a small integer computation.
The scalar functions use only Python integers. The optional NumPy path contracts
the same trilinear form in signed 64-bit arithmetic, in small batches.
"""

from itertools import product, permutations, combinations_with_replacement
from collections import namedtuple
from planes import need

W = namedtuple("W", "r a b c f g o i j k l t")


def form(x, y, z):
    # ordered terms: OOO AAO (including only a single A) AFO
    a = (
        x.r * y.r * z.r
        - x.a * y.b * z.c
        - x.b * y.a * z.c
        - x.a * z.b * y.c
        - x.b * z.a * y.c
        - y.a * z.b * x.c
        - y.b * z.a * x.c
        - (x.a + x.b) * (y.a + y.b) * (z.a + z.b)
    )
    # F on X, A on Y, O on Z
    b = (
        (x.f * y.a + x.g * y.b) * z.c
        + (x.f * z.a + x.g * z.b) * y.c
        + (y.f * x.a + y.g * x.b) * z.c
        + (y.f * z.a + y.g * z.b) * x.c
        + (z.f * x.a + z.g * x.b) * y.c
        + (z.f * y.a + z.g * y.b) * x.c
    )
    return a + b


def minor(v):
    return W(v.r - v.t, v.a, v.b, v.c - v.t, v.f, v.g, 0, 0, 0, 0, 0, 0)


def bad(v):
    return W(v.i + v.j + v.o, v.i, v.j, v.o, v.k, v.l, 0, 0, 0, 0, 0, 0)


def bill(x, y, z):
    a, b, c = map(bad, (x, y, z))
    lost = form(a, b, minor(z)) + form(a, minor(y), c) + form(minor(x), b, c) - 2 * form(a, b, c)
    return form(x, y, z) - lost


def side(v, s):
    return v.c + (v.b + v.g if s else v.a + v.f)


def cost(x, y, z):
    ans = bill(x, y, z)
    for u, v, w in [(x, y, z), (y, z, x), (z, x, y)]:
        for s in (0, 1):
            if side(v, s) == side(w, s) == 53:
                h = max(v.f, w.f) if s else max(v.g, w.g)
                ans -= 2 * (u.c + (48 - u.c + u.o) * (1 + h))
    return ans


def vertices():
    table = set()
    for p, q in ((52, 53), (53, 52), (53, 53)):
        for o, i, j in product(range(4), repeat=3):
            if o + i + j > 3:
                continue
            k, l = p - 48 - o - i, q - 48 - o - j

            def profile(a, b):
                c = 51 - a - b
                if a < i or b < j or b + p - 51 < k or a + q - 51 < l or 3 * (48 - c + o) < a + b:
                    return
                bonus = 3 * int(a + b == 4 and o == 1 and i + j == 2)
                t = c - 3 * o - 3 * (k + l) + bonus
                w = W(51, a, b, c, p - c - a, q - c - b, o, i, j, k, l, t)
                need(0 <= t <= c - o and min(w) >= 0, "count range")
                return w

            # Fix the integer data. Sum four is a separate point. For the
            # remaining region take exact vertices of the truncated triangle.
            A = max(2, i, 3 - o - j)
            B = max(2, j, 3 - o - i)
            corners = {(2, 2), (13 - B, B), (A, 13 - A)}
            if A + B >= 5:
                corners.add((A, B))
            else:
                corners.update([(2, 3), (3, 2)])
            G = {w for a, b in corners if (w := profile(a, b))}
            table.update(G)
            # Check the stated convex reduction independently on all integer points.
            for a in range(2, 12):
                for b in range(2, 14 - a):
                    u = profile(a, b)
                    if not u or u in G:
                        continue
                    need(a + b >= 5 and A <= a and B <= b and a + b <= 13, "domain")

                    def hull(F):
                        n = len(F)
                        for u, v, w in permutations(F, 3):

                            def det(x, y, z):
                                return (y.a - x.a) * (z.b - x.b) - (y.b - x.b) * (z.a - x.a)

                            d = det(u, v, w)
                            if d <= 0:
                                continue
                            h = profile(a, b)
                            p0, p1, p2 = det(h, v, w), det(u, h, w), det(u, v, h)
                            if min(p0, p1, p2) < 0:
                                continue
                            return all(
                                d * x == p0 * y + p1 * z + p2 * r for x, y, z, r in zip(h, u, v, w)
                            )
                        return False

                    need(hull([v for v in G if v.a + v.b >= 5]), "vertex reduction")
    return sorted(table)


def scalar(V):
    rank = lambda w: int(w.a + w.f + w.c == w.b + w.g + w.c)
    val = [None] * 4
    for x, y, z in combinations_with_replacement(V, 3):
        i = rank(x) + rank(y) + rank(z)
        t = cost(x, y, z)
        if val[i] is None or t < val[i]:
            val[i] = t
    return val


def fast(V):
    import numpy as np

    def coord(w):
        return [w.c, w.a, w.b, w.f, w.g, w.o, w.i, w.j, w.k, w.l, w.t]

    def unit(idx):
        c, a, b, f, g, o, i, j, k, l, t = map(int, np.eye(11, dtype="int64")[idx])
        return W(a + b + c, a, b, c, f, g, o, i, j, k, l, t)

    E = list(map(unit, range(11)))
    K = np.array([[[bill(x, y, z) for z in E] for y in E] for x in E], dtype="int64")
    B = np.array([coord(v) for v in V], dtype="int64")
    need(int(np.max(np.abs(K))) <= 20 and int(np.max(np.abs(B))) <= 53, "overflow bound")
    # at most 11^3 terms each bounded by 20 * 53^3.
    M = (B @ K.reshape(11, -1)).reshape(-1, 11, 11)
    Q = np.transpose(M @ B.T, (0, 2, 1))
    base = W(*np.array(V, dtype="int64").T)
    p, q = side(base, 0), side(base, 1)
    both = (p + q == 106) * 1
    val = []
    win = []
    for n in range(4):
        X, Y, Z = [np.where(both == int(n > i))[0] for i in range(3)]
        best = None
        for a in range(0, len(X), 12):
            I = X[a : a + 12]
            W0 = Q[I][:, Y] @ B[Z].T

            def col(A, i):
                return A[[I, Y, Z][i]].reshape([m if j == i else 1 for j, m in enumerate(W0.shape)])

            for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
                for e, d in ((p, base.g), (q, base.f)):
                    W0 -= (
                        2
                        * ((col(e, j) == 53) & (col(e, k) == 53))
                        * (
                            col(base.c, i)
                            + col(48 - base.c + base.o, i) * (1 + np.maximum(col(d, j), col(d, k)))
                        )
                    )
            root = np.unravel_index(W0.argmin(), W0.shape)
            v = int(W0[root])
            entry = [V[m[t]] for m, t in zip((I, Y, Z), root)]
            need(cost(*entry) == v, "scalar verification")
            if best is None or best > v:
                best = v
                which = entry
        val.append(best)
        win.append(which)
    return val, win


def test():
    V = vertices()
    try:
        val, win = fast(V)
    except ImportError:
        val, win = scalar(V), None
    need(val == [134206, 134297, 134266, 134171], "corners")
    return dict(corners=len(V), nonsymmetric=len(V) ** 3, minima=val)


if __name__ == "__main__":
    print(test())
