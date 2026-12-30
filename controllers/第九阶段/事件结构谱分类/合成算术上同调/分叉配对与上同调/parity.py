"""Binary pairings on a complete bipartite graph.  No external packages."""

from itertools import combinations, product
from collections import defaultdict
from math import prod
from argparse import ArgumentParser
import json

BITS = (0, 1)


def need(ok, what):
    if not ok:
        raise ValueError(what)


def dims(D):
    m, n = len(D), len(D[0])
    need(
        m > 0 and n > 0 and all(len(row) == n and set(row) <= set(BITS) for row in D), "binary rectangle"
    )
    return m, n


def rows(D):
    return ["".join(map(str, row)) for row in D]


def parse(spec):
    D = tuple(tuple(map(int, row)) for row in spec.split("/"))
    dims(D)
    return D


def change(D, a, b):
    m, n = dims(D)
    need(len(a) == m and len(b) == n and set(a) | set(b) <= set(BITS), "vertex signs")
    return tuple(tuple(t ^ a[i] ^ b[j] for j, t in enumerate(row)) for i, row in enumerate(D))


def norm(D):
    """Use the first row and column as a spanning tree."""
    return change(D, tuple(row[0] for row in D), tuple(t ^ D[0][0] for t in D[0]))


def odd(D):
    return [(i, j) for i, row in enumerate(norm(D)) for j, t in enumerate(row) if t]


def polar(D, I, J):
    """A witness supported on I x J.  None marks a missing vertex."""
    m, n = dims(D)
    need(I and J and set(I) <= set(range(m)) and set(J) <= set(range(n)), "nonempty subrectangle")
    a = tuple(D[i][J[0]] if i in I else None for i in range(m))
    b = tuple(D[I[0]][j] ^ a[I[0]] if j in J else None for j in range(n))
    need(all(a[i] ^ b[j] == D[i][j] for i in I for j in J), "unbalanced")
    return a, b


def subsets(size):
    return (I for k in range(1, size + 1) for I in combinations(range(size), k))


def rectangles(D):
    """One maximal column set per row set and column signature modulo complement."""
    m, n = dims(D)
    if m > n:
        yield from ((I, J) for J, I in rectangles(tuple(zip(*D))))
        return
    for I in subsets(m):
        groups = defaultdict(list)
        for j in range(n):
            groups[tuple(D[i][j] ^ D[I[0]][j] for i in I[1:])].append(j)
        for J in groups.values():
            yield I, tuple(J)


def direct(D):
    """Independent four-edge test, without gauges or tree reduction."""
    m, n = dims(D)
    for I, J in product(subsets(m), subsets(n)):
        if not any(
            D[i][j] ^ D[k][j] ^ D[i][t] ^ D[k][t]
            for i, k in combinations(I, 2)
            for j, t in combinations(J, 2)
        ):
            yield I, J


def score(I, J, m, n):
    return len(I) * len(J), n * len(I) + m * len(J)


def best(D, weight=False):
    m, n = dims(D)

    def key(v):
        u = score(*v, m, n)
        return u[::-1] if weight else u

    I, J = max(rectangles(D), key=key)
    polar(D, I, J)
    return I, J


def rho(D):
    return prod(map(len, best(D)))


def combine(D, E):
    """XOR with product index sets. This operation changes the contract."""
    dims(D)
    dims(E)
    return tuple(tuple(d ^ e for d in row for e in sub) for row in D for sub in E)


def fibers(D, E, A, B):
    """Pull a balanced rectangle back to the two factors."""
    m, n = dims(D)
    p, q = dims(E)
    polar(combine(D, E), A, B)
    X = defaultdict(list)
    Y = defaultdict(list)
    for t in A:
        i, u = divmod(t, p)
        X[i].append(u)
    for t in B:
        j, v = divmod(t, q)
        Y[v].append(j)
    I, U = tuple(sorted(X)), tuple(max(X.values(), key=len))
    V, J = tuple(sorted(Y)), tuple(max(Y.values(), key=len))
    polar(D, I, J)
    polar(E, U, V)
    need(len(A) * len(B) <= len(I) * len(J) * len(U) * len(V), "fiber inequality")
    return (I, J), (U, V)


def matrices(m, n):
    return (tuple(tuple(b[n * i : n * (i + 1)]) for i in range(m)) for b in product(BITS, repeat=m * n))


def report(D):
    m, n = dims(D)
    I, J = best(D)
    V, W = best(D, True)
    return dict(
        pairing=rows(D),
        tree_normal_form=rows(norm(D)),
        odd_probes=odd(D),
        dimension=(m - 1) * (n - 1),
        area=len(I) * len(J),
        rows=I,
        cols=J,
        weak_width=3 if odd(D) else 2,
        strict_width=4 if odd(D) else 2,
        bad_per_z=m * n - len(I) * len(J),
        weighted_rows=V,
        weighted_cols=W,
        width_three_min_per_z=17 * m * n - 3 * (n * len(V) + m * len(W)),
    )


def undominated(L):
    highest = -1
    for a, b in sorted(set(L), reverse=True):
        if b > highest:
            highest = b
            yield a, b


def shape(D):
    return tuple(undominated((len(I), len(J)) for I, J in rectangles(D)))


def tensor_profile(A, B):
    return tuple(undominated((a * b, c * d) for (a, c), (b, d) in product(A, B)))


def frontier(D, z=2):
    m, n = dims(D)
    need(m >= 2 and n >= 2 and z >= 2, "two test targets")
    one = tuple(undominated((len(I) * len(J), len(I) * n + len(J) * m) for I, J in rectangles(D)))
    pts = ((0, 0),)
    for _ in range(z):
        pts = tuple(undominated((a + c, b + d) for (a, b), (c, d) in product(pts, one)))
    return sorted((17 * m * n * z - 3 * t, m * n * z - good, 2 * m * n * z - t) for good, t in pts)


def power(D, k, z=2):
    m, n = dims(D)
    need(k > 0 and m >= 2 and n >= 2 and z >= 2, "nonempty power")
    top = max((n * i) ** k + (m * j) ** k for i, j in shape(D))
    base = (m * n) ** k
    return dict(
        power=k,
        z_modes=z,
        pairs=base,
        min_bad=(base - rho(D) ** k) * z,
        min_private_sides=(2 * base - top) * z,
        min_codes=(17 * base - 3 * top) * z,
    )


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("pairing", nargs="?", default="00/01")
    p.add_argument("--xor", help="second pairing")
    p.add_argument("--power", type=int, default=1)
    p.add_argument("--z", type=int, default=2)
    a = p.parse_args()
    D = parse(a.pairing)
    if a.xor:
        D = combine(D, parse(a.xor))
    print(
        json.dumps(
            dict(
                matrix=report(D),
                shape=shape(D),
                base_frontier=frontier(D, a.z),
                xor_power=power(D, a.power, a.z),
            ),
            indent=2,
        )
    )
