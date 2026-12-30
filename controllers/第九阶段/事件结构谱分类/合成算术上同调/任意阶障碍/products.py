"""Integer rectangle certificates. No optimization package is required."""

from itertools import product
from collections import Counter
from prime_task import need


def face(x, n=5):
    # Positive label i; negative label n+i is D, B, or a copy attached to H_i.
    return tuple(x) + tuple(n + j for j in range(n) if j not in x)


def expand(seed):
    return [[tuple((j + i + d) % 5 for d in (0, 1)) for i in row] for row in seed for j in range(5)]


def certificates():
    R1 = [[(0, 1)], [(2, 3)], [(4,)]]
    R2 = [
        [(0, 2), (1, 4)],
        [(0, 3), (0, 2)],
        [(0, 4), (3, 4)],
        [(1, 3), (0, 4)],
        [(1, 4), (0, 1)],
        [(1, 4), (2, 3)],
        [(2, 3), (0, 1)],
        [(2, 3), (2, 3)],
    ]
    R3 = expand([(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 3, 3)])
    R4 = expand(
        [
            (0, *x)
            for x in [
                (0, 0, 0),
                (1, 0, 2),
                (1, 2, 0),
                (2, 0, 0),
                (2, 0, 3),
                (2, 3, 0),
                (2, 3, 3),
                (4, 0, 2),
                (4, 2, 0),
                (4, 2, 2),
                (4, 3, 3),
            ]
        ]
    )
    return [R1, R2, R3, R4]


def check(R, t):
    need(
        all(
            len(row) == t and all(set(x) <= set(range(5)) and 0 < len(set(x)) <= 2 for x in row)
            for row in R
        ),
        "not a box",
    )
    A = Counter(w for row in R for w in product(*(face(x) for x in row)))
    return A


def run():
    low = 1
    data = []
    for t, R in enumerate(certificates(), 1):
        low = (low * 5 + 1) // 2
        C = check(R, t)
        need(len(C) == 10 ** t and (t > 3 or len(R) == low), "not tight or incomplete")
        data.append(
            dict(t=t, lower=low, upper=len(R), cover=R, counts=sorted(Counter(C.values()).items()))
        )
    Q = range(5)
    affine = [
        [((a * i + b) % 5, (a * i + b + d) % 5) for i in range(4)] for a in Q for b in Q for d in (1, 2)
    ]
    G = check(affine, 4)
    lost = [w for w in product(range(10), repeat=4) if w not in G]
    expected = {
        tuple((a * i + b) % 5 + 5 * (i == j) for i in range(4)) for j in range(4) for a in Q for b in Q
    }
    need(set(lost) == expected and len(lost) == 100, "missing orientations")
    real = [w for w in lost if max(w) < 8]
    need(len(real) == 60, "three pivot labels")
    return dict(
        rectangles=data,
        affine_50=dict(only_positive=5**4, miss_full=len(lost), miss_used=len(real), example=real[0]),
    )


if __name__ == "__main__":
    print([(x["t"], x["lower"], x["upper"]) for x in run()["rectangles"]])
