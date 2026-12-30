"""Module-limited cost at 53 labels. Return an optimum grouping without floating point."""

from argparse import ArgumentParser
from functools import lru_cache
from collections import Counter
from itertools import product
import json
from price import parity, need


@lru_cache(None)
def z(n):
    return [1, 53, 2801, 2801 * 53, 2801**2][n] if 0 <= n < 5 else 2 * 52**n - 51**n


def best(n, t):
    need(n >= 0 and t >= 1, "bad dimensions")
    B = [(1, 0)]
    for m in range(1, n + 1):
        B.append(min((z(k) * B[m - k][0], k) for k in range(1, min(m, t) + 1)))
    return B


def grouping(n, t):
    B = best(n, t)
    m = n
    blocks = []
    while m:
        k = B[m][1]
        m -= k
        blocks.append(k)
    r = B[n][0]
    return dict(
        copies=n,
        limit=t,
        groups=sorted(blocks, reverse=True),
        codes=r,
        bits=(r - 1).bit_length(),
        unrestricted=z(n),
        unrestricted_bits=(z(n) - 1).bit_length(),
    )


def test():
    checks = 0
    # For t>=6 the integer tests are rho^n <= opt < 2 rho^n; see the sharper text.
    for t in range(1, 33):
        k = 1 if t == 1 else 2 if t <= 5 else t
        for j in range(1, t + 1):
            need(z(k) ** j <= z(j) ** k, "root comparison")
        B = best(128, t)
        for n, (v, j) in enumerate(B):
            need(z(n) <= v and z(k) ** n <= v**k < 2**k * z(k) ** n, "boundary")
            checks += 1
    need(z(5) ** 2 - 2801**5 == 131653737378968 and z(6) < 2801**3, "rate")
    return dict(
        prices=checks,
        cases=[
            grouping(n, t) for n, t in [(5, 2), (6, 5), (10, 5), (12, 6), (18, 2), (18, 6), (18, 18)]
        ],
    )


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("--copies", type=int, default=18)
    a.add_argument("--limit", type=int, default=6)
    p = a.parse_args()
    print(json.dumps(grouping(p.copies, p.limit), indent=2))
