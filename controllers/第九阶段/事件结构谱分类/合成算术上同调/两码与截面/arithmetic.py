"""Integer validation of the six thresholds. All averages use scaled integers."""

from itertools import product
from front import need
from directed import named_paths


def marking():
    # t_i one-mark, u_i two-mark missing i. Triple marks cost nothing.
    # Each missing slot count u_i+t-t_i is at most three.
    mx = 0
    hit = 0
    for v in product(range(4), repeat=6):
        t1, t2, t3, u1, u2, u3 = v
        t = t1 + t2 + t3
        u = u1 + u2 + u3
        w = [u1 + t - t1, u2 + t - t2, u3 + t - t3]
        if max(w) > 3:
            continue
        repeated = 9 - sum(w)
        alone = sum(u for a, u in zip(v[:3], v[3:]) if a)
        if u > alone + 2 * repeated:
            continue
        hit += 1
        mx = max(mx, t + u)
    need(mx == 6, "non-isolated facets")
    return dict(feasible_counts=hit, upper=mx)


def shell(v, w):
    t, p, s = v
    u, h, d = w
    a, b, c = t + 2 + p, 8 - t + s, 40 - p - s
    x, y, z = u + 2 + h, 8 - u + d, 40 - h - d
    F = (
        c * z
        + a * (56 - u + d)
        + x * (56 - t + s)
        - a * x
        + b * (50 + u + h)
        + y * (50 + t + p)
        - b * y
        - 16
    )
    return 50 * F + 20 * (c + z)


def pair():
    # Both differences are independent of the original p_1,s_1 by affinity.
    gain = [10**6] * 2
    for t in range(7):
        for p in range(41):
            for s in range(41 - p):
                w = (t, p, s)
                for i in range(2):
                    u = (0, 1 - i, i)
                    z = (0, 0, 0)
                    g = shell(u, w) - shell(z, w)
                    need(g == shell(w, u) - shell(w, z), "transpose")
                    target = [6 - t + s + 2 * (8 - t + s), t + p + 2 * (2 + t + p)][i]
                    need(g == 50 * target - 20, "increment")
                    gain[i] = min(gain[i], g)
    L = named_paths()["choices"]
    for A, B in product(L, repeat=2):
        cost = sum(shell((a, 0, 0), (b, 0, 0)) for a, b in product(A, B))
        need(cost == 131300 * 256, "averaging over chart pairs")
    need(min(gain) > 0, "monotonicity")
    return dict(gain=gain, averaged=shell((3, 0, 0), (3, 0, 0)), samples=len(L) ** 2 * 256)


def restricted():
    sums = [51 * m + 2 * max(0, 144 - 2 * m) for m in range(53, 89)]
    need(sums[:2] == [2779, 2826] and min(sums) > 2756, "price alternative")
    low = 10**9
    for r, s in product([51, 52], repeat=2):
        for a, b in product(range(1, r), repeat=2):
            if a + b > r:
                continue
            # For fixed a,b the expression is affine in x,y; check vertices.
            for x, y in [(1, 1), (1, s - 1), (s - 1, 1)]:
                f = (r - a - b) * (s - x - y) + 52 * (a + b + x + y) - a * x - b * y
                need(
                    f == r * s + a * y + b * x + (a + b) * (52 - s) + (x + y) * (52 - r), "product count"
                )
                low = min(low, f)
    # For every subset of the 4 actual named endpoints at each fork,
    # use the two directly checked cross-route maps to 16 actual charts.
    d = named_paths()

    def ind(name, side):
        urls = d["routes"][name]
        z = next(t for t in urls if (t["target"].find("1102") >= 0) == (side == 0))
        return z["bits"]

    z1 = "1202/2121"
    z2 = "1220/2112"
    x1, y1 = ind(z1, 0), ind(z1, 1)
    x2, y2 = ind(z2, 0), ind(z2, 1)
    high = 10**8
    for A, B in product(range(16), repeat=2):

        def a(k):
            return A >> (k & 3) & 1

        def b(k):
            return B >> (k & 3) & 1

        total = 0
        for k in range(16):

            def cross(opposite, own):
                return 52 if own else (103 if not opposite else 0)

            total += (
                104 + 104 * (a(k) + b(k)) + cross(a(k ^ x1), b(k ^ y1)) + cross(b(k ^ y2), a(k ^ x2))
            )
        count = 4 * (A.bit_count() + B.bit_count())
        need(total >= 104 * 16 + 156 * count + 206 * max(0, 16 - count) >= 260 * 16, "costly directions")
        high = min(high, total)
    need(low == 2607 and high == 16 * 260, "thresholds")
    return dict(minimal_projection=low, cross_extra=high // 16, large_projection=sums[:2])


def prices():
    # Every nonsorted permutation of the three coordinate types fits a branch.
    cases = set()
    for h in product("SER", repeat=3):
        if h.count("S") >= 2:
            cases.add("standard")
        elif "E" in h:
            cases.add("expanded")
        elif "S" not in h:
            cases.add("restricted")
        else:
            cases.add("mixed")
            need(sorted(h) == list("RRS"), "mixed case")
    need(len(cases) == 4, "trichotomy")
    two = min(51 * 50, 40 * 50 + 10 * 53)
    twoR = min(52 * 50, 45 * 51 + 6 * 50)
    L = dict(
        large=40 * two + 12 * 50**2,
        standard=shell((3, 0, 0), (3, 0, 0)),
        expanded=21 * 2550 + 10 * 52**2 + 18 * two + 2 * 50**2,
        restricted=45 * twoR + 6 * 50**2,
        product=21 * 2607 + 19 * twoR + 10 * 52**2,
        expensive=40 * twoR + 10 * 52**2 + 260,
    )
    need(
        (two, twoR) == (2530, 2595)
        and list(L.values()) == [131200, 131300, 131130, 131775, 131092, 131100],
        "six cases",
    )
    B = 2**17
    mincost = 50**3
    wide = 52**3
    u3 = 2516 * 52
    u2 = 50 * 52**2
    need(mincost < u3 < B < min(L.values()) <= u2 < wide < 2 * B, "bit threshold")
    return dict(
        two=two,
        two_restricted=twoR,
        thresholds=L,
        lower=min(L.values()),
        gap=min(L.values()) - B,
        upper_width2=u2,
        upper_width3=u3,
        spare=B - u3,
        minimum_width_17=3,
    )


def check():
    return dict(marking=marking(), pairs=pair(), restricted=restricted(), threshold=prices())


if __name__ == "__main__":
    print(check())
