"""Minimal maximum incompatible family in an arbitrary catalyst.
Compare a+(3a-1)x^2 to (3a-1)x+a*x^3. Counts are exact integers."""

from math import isqrt
from heapq import heappush, heappop
from catalyst import need, times, carry


def height(d, a):
    return a + d * (d - 1) // 2


def amount(a, d):
    # First d-1 terms on each side, then ceil(a/d) positive tail terms.
    r = (a + d - 1) // d
    return 2 * (d - 1) * a + (d - 1) * d * (2 * d - 1) // 3 + 2 * r * a - r * (r - 1) * d


def profile(a, d):
    z = height(d, a)
    L = []
    while z > 0:
        L.append(z)
        z -= min(len(L), d)
    return tuple(L[::-1] + L)


def steep(a):
    k = isqrt(2 * a)
    return 2 * a * (1 + 2 * k) - k * (k + 1) * (2 * k + 1) // 3


def check(a, R):
    d = times((a, 1 - 2 * a, a), R)
    need(all(x >= 0 for x in d), "local curvature")
    # Check comparison independently at h=2 and h=5.
    P = (a, 0, 3 * a - 1)
    Q = (0, 3 * a - 1, 0, a)
    for h in (2, 5):
        need(carry(times(P, R), times(Q, R), h) >= 0, "not a catalyst")
    return True


def optimum(a):
    need(type(a) is int and a > 0, "positive parameter")
    data = []
    for d in range(1, isqrt(2 * a) + 2):
        if height(d, a) < 2 * a:
            data.append((amount(a, d), d))
    n, d = min(data)
    need(n < steep(a), "large maximum could intervene")
    R = profile(a, d)
    need(n == sum(R), "sum formula")
    check(a, R)
    return dict(
        parameter=a,
        alpha=n,
        steps=[t for s, t in data if s == n],
        profile=R,
        degree=len(R) - 1,
        large_height_bound=steep(a),
    )


def shortest(E, upper):
    """Dijkstra with coefficient history as state. No shape assumption.
    E(0)>0. A path starts with a positive coefficient, ends after d zeros."""
    d = len(E) - 1
    need(upper >= 1 and d >= 1 and E[0] > 0, "search")
    Q = [(0, (), (0,) * d)]
    seen = {}
    while Q:
        cost, L, S = heappop(Q)
        if L and not any(S):
            R = L[:-d]
            need(sum(R) == cost and all(a >= 0 for a in times(E, R)), "path")
            return cost, R, len(seen)
        if L and S in seen:
            continue
        if L:
            seen[S] = cost
        a = sum(x * y for x, y in zip(S, E[1:]))
        lower = max(int(not L), -(a // E[0]))
        for x in range(lower, upper - cost + 1):
            T = (x,) + S[:-1]
            if T not in seen:
                heappush(Q, (cost + x, L + (x,), T))
    return None


def min_degree(a):
    # E=a + (1-2a)x+a x^2. Generate the first nonpositive sine coefficient
    # by an integral recurrence instead of rounding an angle.
    x, y = 0, 1
    n = 0
    while True:
        u = (2 * a - 1) * y - a * a * x
        if u <= 0:
            break
        x, y = y, u
        n += 1
    # Integer multiplier with r_j = a^n sin((j+1)theta)/sin(theta).
    L = [a**n]
    if n:
        L.append((2 * a - 1) * a ** (n - 1))
    for _ in range(2, n + 1):
        L.append(((2 * a - 1) * L[-1] - a * L[-2]) // a)
    need(all(x > 0 for x in L), "premature truncation")
    check(a, L)
    return n, L


def replay():
    first = []
    for a in range(1, 65):
        z = optimum(a)
        n, L = min_degree(a)
        need(n <= z["degree"], "minimum degree")
        if a <= 10:
            c, _, s = shortest((a, 1 - 2 * a, a), z["alpha"])
            need(c == z["alpha"], "path comparison")
            z["states"] = s
        if a <= 10 or a in (15, 16, 31, 32, 33, 64):
            z["first_degree"] = n
            first.append(z)
    return dict(
        finite=64,
        examples=first,
        large=[
            {k: z[k] for k in ("parameter", "alpha", "steps", "degree")}
            for z in map(optimum, (100, 1000, 10000, 100000, 1000000))
        ],
    )


if __name__ == "__main__":
    from argparse import ArgumentParser
    import json

    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, nargs="?", default=6)
    o = p.parse_args()
    z = optimum(o.a)
    z["first_degree"] = min_degree(o.a)[0]
    print(json.dumps(z))
