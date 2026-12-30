"""Exact r-layer partial covering and a separate vertex-based optimizer."""

from functools import lru_cache
from itertools import groupby, product
from layered import cells, need, mask


def faces(S):
    return tuple(x for x in range(1 << S["n"]) if not any(x & g == g for g in S["active"]))


def maximal(T):
    R = set(T)
    A = 0
    for x in T:
        A |= x
    return tuple(x for x in T if not any(x | 1 << i in R for i in cells(A & ~x)))


def norm(n, r, b):
    B = (b,) * n if type(b) is int else tuple(b)
    need(r >= 1 and len(B) == n and all(type(v) is int and 1 <= v <= r for v in B), "layer demands")
    return B


def tally(n, L):
    return tuple(sum((F >> v) & 1 for F in L) for v in range(n))


def base(n, r, h, b, colors, long):
    m = long.bit_count()
    need(len(colors) == r, "layer count")
    count = tally(n, colors)
    need(all(x == (b[v] if (long >> v) & 1 else 0) for v, x in enumerate(count)), "column count")
    t = h * r + sum(b) + n - m
    return dict(
        layers=r, loads=b, selected=long, paid=n - m, faces=colors, codes=t, bits=(t - 1).bit_length()
    )


def trim(n, r, h, b, L):
    rem = list(b)
    X = 0
    for i in range(n):
        if sum(1 for s in L if s >> i & 1) >= b[i]:
            X |= 1 << i
    C = []
    for s in L:
        t = 0
        for i in cells(s & X):
            if rem[i]:
                t |= 1 << i
                rem[i] -= 1
        C.append(t)
    return base(n, r, h, b, C, X)


def price(S, r, b=1):
    n = S["n"]
    h = S["w"] ** 2 + 3
    B = norm(n, r, b)
    U = maximal(faces(S))

    @lru_cache(None)
    def best(q, t):
        # If a vertex cannot meet its quota, it no longer affects the value.
        if t == 0 or not any(q):
            return q.count(0), (0,) * t
        active = mask(i for i, x in enumerate(q) if 0 < x <= t)
        if not active:
            return q.count(0), (0,) * t
        option = maximal(tuple(sorted({a & active for a in U})))
        top = -1
        for a in option:
            p = tuple(x - ((a >> i) & 1) if x <= t else r + 1 for i, x in enumerate(q))
            value, L = best(p, t - 1)
            if value > top:
                top = value
                result = (a,) + L
                if top == q.count(0) + active.bit_count():
                    break
        return top, result

    Y, L = best(B, r)
    d = trim(n, r, h, B, L)
    need(Y + d["paid"] == n, "optimizer")
    return d


def vertical(S, r, b=1):
    # An independent search over column subsets, with symmetry breaking.
    # Unlike price(), it does not enumerate the faces of S.
    n = S["n"]
    B = norm(n, r, b)
    N = range(n)
    inc = [tuple(g for g in S["active"] if g >> i & 1) for i in N]
    order = sorted(N, key=lambda i: (-B[i], -len(inc[i]), i))

    @lru_cache(None)
    def rec(j, M):
        if j == n:
            return 0, M
        i = order[j]
        R = []
        for x, c in groupby(M):
            cap = sum(1 for _ in c)
            accepted = not any((x | 1 << i) & g == g for g in inc[i])
            R.append((x, cap, accepted))
        best = -1
        for a in product(*(range(min(c, B[i]) + 1 if good else 1) for x, c, good in R)):
            if sum(a) != B[i]:
                continue
            T = []
            for k, (x, c, good) in zip(a, R):
                T += [x] * (c - k) + [x | 1 << i] * k
            z, L = rec(j + 1, tuple(sorted(T)))
            if z + 1 > best:
                best = z + 1
                ans = L
                if best == n - j:
                    return best, ans
        z, L = rec(j + 1, M)
        return (best, ans) if best >= z else (z, L)

    m, L = rec(0, (0,) * r)
    z = trim(n, r, S["w"] ** 2 + 3, B, L)
    need(m + z["paid"] == n, "columns")
    return z


def checked(S, r, b=1):
    A = price(S, r, b)
    B = vertical(S, r, b)
    need(A["codes"] == B["codes"], "cover disagreement")
    return A


def minimum_layers(S, b):
    n = S["n"]
    T = norm(n, b if type(b) is int else max(b), b)
    l = max(T)
    u = sum(T)
    while l < u:
        m = (l + u) // 2
        if price(S, m, T)["paid"]:
            l = m + 1
        else:
            u = m
    L = price(S, l, T)
    need(not L["paid"], "upper quota")
    return L
