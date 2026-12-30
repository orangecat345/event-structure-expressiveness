"""A family with arbitrarily late first distinguishing demand.
Only 2*k covering columns and at most 4*k names are used."""

from period import need, analyze
from itertools import combinations_with_replacement
import json


def chain(k):
    need(k >= 2, "need k>=2")
    A = (1 << k) - 1
    U = (1 << (2 * k)) - 1
    rows = {A, U ^ A}
    for i in range(k):
        for j in range(i, min(i + 2, k)):
            T = (A ^ (1 << i)) | (1 << (k + j))
            rows.update((T, U ^ T))
    V = tuple(sorted(rows))
    F = tuple(sum(1 << i for i, x in enumerate(V) if x >> j & 1) for j in range(2 * k))
    need(len(set(F)) == 2 * k and all(2 * t.bit_count() == len(V) for t in F), "incomparable stars")
    need(all(x.bit_count() == k and U ^ x in rows for x in V), "paired names")
    return V, F


def schedule(k, b, extra=True):
    need(b >= 0, "negative demand")
    q, r = divmod(b, k)
    return [q + int(i < r) for i in range(k)] + [
        q + int(i < r or (extra and r > 0 and i == r)) for i in range(k)
    ]


def test_schedule(k, b, V=None):
    if V is None:
        V, _ = chain(k)
    w = schedule(k, b)
    loads = [sum(w[i] for i in range(2 * k) if v >> i & 1) for v in V]
    need(min(loads) == b and sum(w) == 2 * b + int(bool(b % k)), "schedule fails")
    z = schedule(k, b, False)
    deficits = [v for v in V if sum(z[i] for i in range(2 * k) if v >> i & 1) < b]
    need(sum(z) == 2 * b and len(deficits) == int(bool(b % k)), "actual penalty")
    return sum(w)


def direct(k, b):
    """Check every unordered list shorter by one, without the lattice LP."""
    V, F = chain(k)
    c = test_schedule(k, b, V)
    examined = 0
    for a in combinations_with_replacement(F, c - 1):
        examined += 1
        need(any(sum(1 for y in a if y >> i & 1) < b for i in range(len(V))), "shorter")
    return [k, b, c, examined]


def family():
    exact = []
    for k in range(2, 9):
        V, F = chain(k)
        hints = {b: dict(zip(F, schedule(k, b))) for b in range(1, k)} if k > 2 else None
        result = analyze(F, hints=hints)
        need(result["period"] == k and result["fractional"] == "2", "family period")
        need(result["offsets"] == ["0"] + ["1"] * (k - 1), "family charges")
        exact.append(
            dict(
                k=k,
                names=len(V),
                stars=len(F),
                period=result["period"],
                offsets=result.get("offsets"),
                first=[test_schedule(k, b, V) for b in range(1, 2 * k + 2)],
            )
        )
    smaller = [direct(k, b) for k in range(2, 8) for b in range(1, min(k, 4) + 1)]
    ranges = []
    for k in [2, 3, 4, 5, 6, 7, 11, 12, 13, 17, 29, 37, 53]:
        V, F = chain(k)
        bs = list(range(4 * k + 2)) + [10**50 + r for r in range(k)]
        for b in bs:
            test_schedule(k, b, V)
        ranges.append([k, len(V), len(bs)])
    return dict(lp=exact, brute=smaller, lists=sum(x[3] for x in smaller), schedules=ranges)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int)
    cli.add_argument("b", type=int)
    cli.add_argument("--brute", action="store_true")
    a = cli.parse_args()
    if a.k < 2 or a.b < 1:
        cli.error("k >= 2 and b >= 1 needed")
    V, F = chain(a.k)
    r = dict(
        k=a.k, b=a.b, names=V, facets=F, counts=schedule(a.k, a.b), layers=test_schedule(a.k, a.b, V)
    )
    if a.brute:
        r["one_short"] = direct(a.k, a.b)[3]
    print(json.dumps(r))
