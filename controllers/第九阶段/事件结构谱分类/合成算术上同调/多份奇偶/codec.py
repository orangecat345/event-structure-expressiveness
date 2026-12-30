"""Dense integer encoding for the optimal products. Step sees a code and one named
input, never a physical cut. No allocation proportional to the product price.
"""

from math import prod
from itertools import product
from price import exact, parity, paired, need
from palette import palette


def pack(bases, digits):
    need(len(bases) == len(digits), "arity")
    n = 0
    for b, d in zip(bases, digits):
        need(0 <= d < b, "digit")
        n = b * n + d
    return n


def unpack(bases, n):
    need(type(n) is int and 0 <= n < prod(bases), "code not in range")
    d = []
    for b in reversed(bases):
        n, x = divmod(n, b)
        d.append(x)
    return tuple(reversed(d))


class Parity:
    def __init__(self, B):
        self.B = tuple(B)
        self.n = parity(B)
        self.all = [1]
        self.clean = [1]
        for b in reversed(self.B):
            self.all.append(self.all[-1] * b)
            self.clean.append(self.clean[-1] * (b - 1))

    def rank(self, w, p):
        # w has symbols in 1,...,b. A one denotes a hidden centre/leaf bit.
        n = pack(self.B, [x - 1 for x in w])
        if not p:
            return n
        need(1 in w, "odd flag needs a variable")
        # Lexicographic rank after removing words without any ones.
        skipped = 0
        for k, x in enumerate(w):
            if x == 1:
                break
            skipped += (x - 2) * self.clean[len(w) - 1 - k]
        return self.all[-1] + n - skipped

    def unrank(self, n):
        need(0 <= n < self.n, "parity range")
        if n < self.all[-1]:
            return tuple(d + 1 for d in unpack(self.B, n)), 0
        n -= self.all[-1]
        w = []
        for i, b in enumerate(self.B):
            j = len(self.B) - 1 - i
            if n < self.all[j]:
                w.append(1)
                w.extend(t + 1 for t in unpack(self.B[i + 1 :], n))
                return tuple(w), 1
            q, n = divmod(n - self.all[j], self.all[j] - self.clean[j])
            need(q < b - 1, "too many choices")
            w.append(q + 2)
        raise ValueError("odd flag without leaf")

    def encode(self, row):
        return self.rank([a or 1 for a in row], row.count(0) % 2)

    def view(self, n):
        return self.unrank(n)[0]

    def step(self, n, j, u, P):
        w, p = self.unrank(n)
        if w[j] != 1:
            S = (w[j],)
        elif w.count(1) == 1:
            S = (1 - p,)
        else:
            S = (0, 1)
        ids = [i for i in S if u in P.D[i]]
        need(len(ids) == 1, "illegal input for the code")
        x = ids[0]
        y = P.D[x][u]
        v = list(w)
        v[j] = y or 1
        return self.rank(v, p ^ (x == 0) ^ (y == 0))


class Pair:
    def __init__(self, b, c, m):
        self.b = b
        self.c = c
        self.m = m
        self.n = paired(b, c, m)

    def encode(self, row):
        i, j = row
        need(0 <= i <= self.b and 0 <= j <= self.c, "local pair")
        if i * j:
            return (i - 1) * self.c + (j - 1)
        if i == j == 0:
            return 0
        if i == 0 or i <= self.m:
            return self.b * self.c + i + j - 1
        return self.b * self.c + self.c + i - self.m - 1

    def options(self, n):
        need(0 <= n < self.n, "pair range")
        if n == 0:
            return [(1, 1), (0, 0)]
        if n < self.b * self.c:
            a, b = divmod(n, self.c)
            return [(a + 1, b + 1)]
        v = n - self.b * self.c + 1
        if v <= self.m:
            return [(v, 0), (0, v)]
        if v <= self.c:
            return [(0, v)]
        return [(v - self.c + self.m, 0)]

    def view(self, n):
        return self.options(n)[0]

    def step(self, n, j, u, P):
        R = set()
        for row in self.options(n):
            x = row[j]
            if u not in P.D[x]:
                continue
            t = list(row)
            t[j] = P.D[x][u]
            R.add(self.encode(t))
        need(len(R) == 1, "illegal or ambiguous input")
        return next(iter(R))


class Controller:
    def __init__(self, masks, base=False):
        plan = exact(masks, base)
        self.plan = plan
        self.axes = [palette(m, base) for m in plan["masks"]]
        self.segments = []
        for i, j in plan["strong_pairs"]:
            x = self.axes[i]
            y = self.axes[j]
            self.segments.append(((i, j), Pair(x.B, y.B, min(x.d, y.d))))
        I = tuple(plan["parity_axes"])
        if I:
            self.segments.append((I, Parity([self.axes[i].B for i in I])))
        self.bases = [h.n for _, h in self.segments]
        self.n = prod(self.bases)
        self.position = {i: (t, k) for t, (I, _) in enumerate(self.segments) for k, i in enumerate(I)}
        need(self.n == plan["codes"] and len(self.position) == len(self.axes), "layout")
        self.start = self.encode([p.start for p in self.axes])

    def encode(self, row):
        need(len(row) == len(self.axes), "wrong arity")
        return pack(self.bases, [h.encode([row[i] for i in I]) for I, h in self.segments])

    def read(self, q):
        R = [None] * len(self.axes)
        for n, (I, h) in zip(unpack(self.bases, q), self.segments):
            for i, x in zip(I, h.view(n)):
                R[i] = self.axes[i].O[x]
        return tuple(R)

    def step(self, q, i, u):
        a = list(unpack(self.bases, q))
        k, j = self.position[i]
        a[k] = self.segments[k][1].step(a[k], j, u, self.axes[i])
        return pack(self.bases, a)


if __name__ == "__main__":
    C = Controller([0] * 11)
    q = C.start
    for i, u in [(0, 8), (1, 9), (0, 9), (0, 10), (0, 11), (0, 2), (0, 0)]:
        r = C.step(q, i, u)
        print(q, (i, u), r, C.read(r)[:2])
        q = r
