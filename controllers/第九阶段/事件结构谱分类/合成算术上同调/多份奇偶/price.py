"""Exact star-product price at one extra projected class per factor.
The small profile optimizer is independent of the physical transition table.
All comparisons use integers. A report mask names additional registration bits.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from math import prod
from functools import lru_cache
import json


def need(x, msg):
    if not x:
        raise ValueError(msg)


def size(mask):
    need(type(mask) is int and 0 <= mask <= 7, "registration report mask must be 0 through 7")
    return 52 + 2 * mask.bit_count()


def degree(mask):
    return 1 if mask == 7 else 7


def parity(B):
    return 2 * prod(B) - prod(b - 1 for b in B)


def paired(b, c, m):
    need(1 <= m <= min(b, c), "bad number of leaves")
    return b * c + b + c - m


def table_cost(B, D, M):
    w = set()
    v = 1
    for i, j in M:
        need(i != j and min(D[i], D[j]) >= 2 and not w & {i, j}, "bad strong pairs")
        v *= paired(B[i], B[j], min(D[i], D[j]))
        w.update((i, j))
    return (
        v
        * parity([b for i, b in enumerate(B) if i not in w and D[i]])
        * prod(b + 1 for i, b in enumerate(B) if not D[i])
    )


def all_matchings(S):
    if not S:
        yield ()
        return
    a, *T = S
    yield from all_matchings(T)
    for i, b in enumerate(T):
        for m in all_matchings(T[:i] + T[i + 1 :]):
            yield ((a, b),) + m


def general(B, D):
    """Exact for a *fixed* list of local star alphabets, including rigid ones."""
    B, D = tuple(B), tuple(D)
    need(len(B) == len(D) and all(1 <= b and 0 <= d <= b for b, d in zip(B, D)), "bad local alphabets")

    @lru_cache(None)
    def solve(U, R):
        if not U:
            return parity([B[i] for i in R]), ()
        i, *V = U
        best = solve(tuple(V), R + (i,))
        if D[i] >= 2:
            for k, j in enumerate(V):
                if D[j] < 2:
                    continue
                c, m = solve(tuple(V[:k] + V[k + 1 :]), R)
                best = min(best, (paired(B[i], B[j], min(D[i], D[j])) * c, ((i, j),) + m))
        return best

    # Use the five-factor threshold for long products in the proved range only.
    active = tuple(i for i, d in enumerate(D) if d)
    if len(active) >= 5 and all(52 <= B[i] <= 58 and D[i] <= 7 for i in active):
        ans, m = parity([B[i] for i in active]), ()
    else:
        ans, m = solve(active, ())
    ans *= prod(B[i] + 1 for i, d in enumerate(D) if not d)
    need(table_cost(B, D, m) == ans, "bad optimizer")
    return ans, m


def exact(masks, base=False):
    masks = tuple(masks)
    need(not (base and any(masks)), "base here means the 263 cuts with no extra reports")
    B = tuple(map(size, masks))
    D = tuple(1 if base else degree(h) for h in masks)
    best, M = general(B, D)
    loose = [i for i in range(len(B)) if all(i not in t for t in M)]
    full = prod(b + 1 for b in B)
    return dict(
        masks=masks,
        base=base,
        alphabet=[b + 1 for b in B],
        degrees=D,
        strong_pairs=M,
        parity_axes=loose,
        codes=best,
        bits=(best - 1).bit_length(),
        independent=full,
        independent_bits=(full - 1).bit_length(),
        parity_only=parity(B),
    )


def bounds():
    # Products minus joint parity. Each difference is affine in each individual b.
    # Corners certify the whole real box, integer enumeration is a second check.
    tests = {}
    for m, k in ((1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)):

        def excess(G):
            return prod(paired(G[2 * i], G[2 * i + 1], 7) for i in range(m)) * parity(
                G[2 * m :]
            ) - parity(G)

        values = [excess(g) for g in product((52, 54, 56, 58), repeat=2 * m + k)]
        corners = [excess(g) for g in product((52, 58), repeat=2 * m + k)]
        need((min(corners), max(corners)) == (min(values), max(values)), "corner bound")
        tests[f"{m},{k}"] = [min(values), max(values)]
    need(
        list(tests.values())
        == [
            [-6, -6],
            [-148, -88],
            [2816, 6848],
            [-15262, -12430],
            [359460, 712104],
            [30596874, 49446978],
        ],
        "corner ledger",
    )
    return tests


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--copies", type=int, help="ordinary cycles, each with 53 projected states")
    g.add_argument("--reports", nargs="+", type=int, help="explicit registration masks")
    p.add_argument("--base", action="store_true", help="263 cuts without early registration")
    a = p.parse_args()
    n = 5 if a.copies is None else a.copies
    need(n >= 1, "positive copy count")
    print(json.dumps(exact(a.reports if a.reports is not None else [0] * n, a.base), indent=2))
