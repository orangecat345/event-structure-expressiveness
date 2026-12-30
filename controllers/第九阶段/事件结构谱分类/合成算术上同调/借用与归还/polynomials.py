"""Independent finite checks for polynomial tests and representative maps."""

from itertools import product
from collections import Counter
from catalyst import (
    report,
    decision,
    interval,
    positive_axis,
    need,
    witness,
    carry,
    power,
    times,
    binomial,
)
from names import lift
from capacity import tags


def catalog():
    # Cases include all four positive branches and failures at the
    # endpoints, outside the interval and at an irrational contact.
    data = [
        ((1, 1), (1, 1), 2, "equal", True),
        ((0, 0, 2), (1, 1, 0, 1), 2, "strict", True),
        ((1, 0, 2), (0, 2, 0, 1), 2, "at_one", True),
        ((0, 3, 0, 1), (2, 0, 3), 2, "at_h", True),
        ((2, 0, 1), (0, 3), 2, "both", False),
        ((0, 4), (4, 0, 1), 3, "inside", False),
        ((0, 0, 4), (4, 0, 0, 0, 1), 3, "inside", False),
        ((3, 0, 1), (0, 4), 2, "at_one", False),
        ((0, 5), (2, 0, 2), 2, "spectrum", False),
        ((0, 1, 4), (4, 0, 0, 2), 3, "strict", True),
    ]
    out = []
    for P, Q, h, case, ok in data:
        w = report(P, Q, h)
        need(w["reason"] == case and w["catalytic"] == ok, "branch")
        if ok and not w["ordinary"] and w["first_binomial"]["n"] <= 2:
            C = binomial(1, 1, w["first_binomial"]["n"])
            w["named"] = lift(times(P, C), times(Q, C), h, 2)
            need(w["named"]["labels"] == 1, "joint map")
        out.append(w)
    return out


def sign_test():
    # Independent signs from factorizations. Roots at zero and at the
    # endpoints, even multiplicities and several distinct odd roots.
    i = j = 0
    for factors in product(range(4), repeat=5):
        D = (1,)
        T = (-2, 0, 1, 2, 3)
        for z, n in zip(T, factors):
            D = times(D, power((-z, 1), n))
        for sign in (-1, 1):
            P = tuple(sign * x for x in D)
            S = positive_axis(P)
            a = sum(n % 2 for n, z in zip(factors, T) if z > 0)
            b = sum(n > 0 for n, z in zip(factors, T) if z > 0)
            need(
                S["positive_odd"] == a
                and S["weak"] == (sign > 0 and a == 0)
                and S["strict"] == (sign > 0 and b == 0),
                "positive roots",
            )
            i += 1
            for h in (2, 3):
                u = interval(P, h)
                negative = sign * (-1) ** sum(m for r, m in zip(T, factors) if r >= 2) < 0
                weak = not negative and not any(m % 2 for r, m in zip(T, factors) if 1 < r < h)
                strict = weak and not any(m > 0 for r, m in zip(T, factors) if 1 <= r <= h)
                need((u["weak"], u["strict"]) == (weak, strict), "closed interval")
                j += 1
    return dict(axis=i, interval=j)


def finite(limit=4):
    classes = Counter()
    Rmax = 0
    sample = 0
    for h in [2, 3]:
        for D in product(range(-limit, limit + 1), repeat=4):
            P = tuple(max(0, -x) for x in D)
            Q = tuple(max(0, x) for x in D)
            Z = decision(P, Q, h)
            key = (
                "direct"
                if Z["ordinary"]
                else "borrow" if Z["catalytic"] else "only limit" if Z["asymptotic"] else "separated"
            )
            classes[key] += 1
            if key == "borrow":
                n = witness(P, Q, h)["n"]
                Rmax = max(n, Rmax)
                R = binomial(1, 1, n)
                need(n > 0 and carry(times(P, R), times(Q, R), h) >= 0, "witness")
            if key in ("only limit", "separated"):
                for C in ((1, 1), (2, 1, 1), (1, 0, 1), (1, 2, 3, 2, 1)):
                    need(carry(times(P, C), times(Q, C), h) < 0, "unexpected witness")
                    sample += 1
    return dict(
        tested=sum(classes.values()), classes=dict(classes), max_binomial=Rmax, rejections=sample
    )


def prices():
    # Two opposite translations of h+x^2 and (1+h)x.
    rows = []
    for h in (2, 3, 4, 7):
        for n in range(1, 81):
            A = binomial(h, 2, n)
            B = (0,) * n + ((h + 1) ** n,)
            f, g = tags(A, B, h), tags(B, A, h)
            need(f == 2, "forward labels")
            t = sum(a * h ** min(i, n) for i, a in enumerate(A))
            need(g == -(-(((h + 1) * h) ** n) // t), "reverse formula")
            if n in (1, 2, 3, 4, 5, 10, 20, 40, 80):
                rows.append((h, n, f, g))
    return rows


if __name__ == "__main__":
    print(sign_test(), finite())
