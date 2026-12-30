"""Exact catalytic comparison on sums of powers of U(k*h,k), h,k>=2.
Coefficients are given in ascending order. The decision itself does not
enumerate catalysts. A yes answer can include the first working (1+B)^n."""

from pathlib import Path
from fractions import Fraction
from math import gcd, lcm
from argparse import ArgumentParser
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "方向数与渐近谱"))
from capacity import need, pad, times, power, evaluate, carry, binomial, optimal


def clean(A):
    a = list(A)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def primitive(A):
    a = clean(A)
    if not a:
        return ()
    scale = lcm(*(x.denominator for x in a))
    b = [int(x * scale) for x in a]
    g = gcd(*b)
    return tuple(x // g for x in b)


def divide(A, B):
    need(bool(B) and B[-1], "zero divisor")
    r = list(clean(A))
    q = [0] * max(0, len(r) - len(B) + 1)
    while len(r) >= len(B):
        j = len(r) - len(B)
        x = Fraction(r[-1], B[-1])
        q[j] = x
        for i, b in enumerate(B):
            r[i + j] -= b * x
        while r and not r[-1]:
            r.pop()
    return clean(q), clean(r)


def exact(A, B):
    q, r = divide(A, B)
    need(not r and all(x.denominator == 1 for x in q), "not integrally divisible")
    z = tuple(map(int, q))
    need(times(z, B) == tuple(A), "factor mismatch")
    return z


def changes(A):
    T = [x > 0 for x in A if x]
    return sum(a != b for a, b in zip(T, T[1:]))


def sturm(A):
    T = [primitive(A)]
    if len(T[0]) == 1:
        return T
    T.append(primitive([i * v for i, v in enumerate(A) if i]))
    while True:
        _, r = divide(T[-2], T[-1])
        if not r:
            break
        T.append(primitive([-x for x in r]))
    return T


def positive_axis(A, trace=False):
    """Counts distinct positive roots and those with odd multiplicity.
    Factor out a power of x. Stopping a Sturm chain at the gcd counts
    distinct roots. Repeating on gcds records the multiplicities."""
    A = primitive(A)
    if not A:
        return dict(strict=False, weak=True, zero=True)
    i = next(i for i, x in enumerate(A) if x)
    A = A[i:]
    first = A[0] > 0
    levels = []
    while len(A) > 1:
        T = sturm(A)
        l = changes([p[0] for p in T])
        r = changes([p[-1] for p in T])
        rec = dict(at_zero=l, at_infinity=r, positive=l - r)
        if trace:
            rec["chain"] = T
        levels.append(rec)
        A = T[-1]
    counts = [e["positive"] for e in levels]
    need(all(x >= y for x, y in zip(counts, counts[1:] + [0])), "root counts")
    odd = sum(counts[::2]) - sum(counts[1::2])
    return dict(
        strict=first and not any(counts),
        weak=first and not odd,
        zero=False,
        initial_positive=first,
        power_of_x=i,
        positive_odd=odd,
        levels=levels,
    )


def interval(D, h, trace=False):
    """x=(1+ht)/(1+t). Derivatives and endpoint checks are exact."""
    lo = evaluate(D, 1)
    hi = evaluate(D, h)
    m = len(D) - 1
    r = [0] * (m + 1)
    for i, d in enumerate(D):
        if d:
            for j, v in enumerate(times(power((1, h), i), power((1, 1), m - i))):
                r[j] += d * v
    Z = positive_axis(r, trace)
    return dict(
        lo=lo,
        hi=hi,
        strict=(lo > 0 and hi > 0 and Z["strict"]),
        weak=(lo >= 0 and hi >= 0 and Z["weak"]),
        transformed=clean(r),
        root=Z,
    )


def generalized(P, Q, h, d, trace=False):
    """Any all-pair generator with fractional price h>1 and integer rank d."""
    h = Fraction(h)
    need(type(d) is int and d >= h > 1 and all(type(i) is int and i >= 0 for i in (*P, *Q)), "domain")
    D = clean(b - a for a, b in pad(P, Q))
    z = interval(D, h, trace)
    cert = {}
    if not D:
        case = "equal"
        yes = True
    elif not z["weak"]:
        case = "spectrum"
        yes = False
    elif z["strict"]:
        case = "strict"
        yes = True
    elif z["lo"] == 0 and z["hi"] == 0:
        case = "both"
        yes = False
    elif z["lo"] == 0 or z["hi"] == 0:
        lower = z["lo"] == 0
        case = "at_one" if lower else "at_h"
        E = exact(D, (-1, 1) if lower else (h.numerator, -h.denominator))
        cert = dict(quotient=E, root=positive_axis(E, trace))
        yes = cert["root"]["strict"]
        if not lower and yes and h != d:
            yes = False
            case = "derivative"
    else:
        case = "inside"
        yes = False
    L, W, direct = None, None, None
    if h == d or sum(P) == sum(Q):
        # At equal component count only upward matching is possible,
        # so any integer base >1 gives the correct yes/no result.
        L, W = carry(P, Q, d, 1, True)
        direct = L >= 0
    if not yes:
        need(not direct, "inconsistent ordinary order")
        direct = False
    need(not yes or z["weak"], "inconsistent asymptotic order")
    return dict(
        ordinary=direct,
        catalytic=yes,
        asymptotic=z["weak"],
        reason=case,
        difference=D,
        interval=z,
        endpoint=cert,
        slack=L,
        weights=W,
    )


def decision(P, Q, h, trace=False):
    need(type(h) is int and h >= 2, "integer base")

    # Keep exact integer diagnostics in the ordinary interface.
    def convert(x):
        if isinstance(x, Fraction):
            need(x.denominator == 1, "nonintegral diagnostic")
            return int(x)
        if isinstance(x, dict):
            return {k: convert(v) for k, v in x.items()}
        if isinstance(x, (tuple, list)):
            return type(x)(convert(y) for y in x)
        return x

    return convert(generalized(P, Q, h, h, trace))


def witness(P, Q, h):
    """Only enter the search after a positive exact decision.
    The proof gives termination and persistence once a witness is found."""
    if not decision(P, Q, h)["catalytic"]:
        return None

    def status(n):
        T = binomial(1, 1, n)
        return carry(times(P, T), times(Q, T), h, 1, True)

    a = b = 0
    while status(b)[0] < 0:
        b = 2 * b + 1
    while a < b:
        m = (a + b) // 2
        if status(m)[0] < 0:
            a = m + 1
        else:
            b = m
    need(status(b)[0] >= 0 and (not b or status(b - 1)[0] < 0), "wrong first n")
    return dict(n=b, slack=status(b)[0], previous=status(b - 1) if b else None)


def report(P, Q, h, plan=False, find=True):
    z = decision(P, Q, h, True)
    if find and z["catalytic"]:
        z["first_binomial"] = a = witness(P, Q, h)
        if plan and any(P):
            R = binomial(1, 1, a["n"])
            z["allocation"] = optimal(times(P, R), times(Q, R), h, True)["plan"]
    return dict(h=h, P=P, Q=Q, **z)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--P", type=int, nargs="+", default=[2, 0, 1])
    cli.add_argument("--Q", type=int, nargs="+", default=[0, 3])
    cli.add_argument("--h", type=Fraction, default=Fraction(2))
    cli.add_argument(
        "--rank", type=int, help="integer rank when different from the fractional value --h"
    )
    cli.add_argument(
        "--plan", action="store_true", help="include an explicit, possibly exponential, allocation"
    )
    cli.add_argument("--decide-only", action="store_true")
    o = cli.parse_args()
    if o.rank is None and o.h.denominator > 1:
        cli.error("supply --rank with a fractional generator")
    rank = o.rank if o.rank is not None else int(o.h)
    if o.h == rank:
        obj = report(o.P, o.Q, rank, o.plan, not o.decide_only)
    else:
        if o.plan:
            cli.error("--plan requires a generator with d=tau")
        obj = dict(h=o.h, rank=rank, P=o.P, Q=o.Q, **generalized(o.P, o.Q, o.h, rank, True))
    print(json.dumps(obj, sort_keys=True, default=str))
