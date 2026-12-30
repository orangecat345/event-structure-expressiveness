"""The smallest all-pair models with an integral fractional price and d>tau.
Use elementary integer row/column operations and exact rational LP."""

from itertools import combinations, permutations, product
from collections import Counter
from math import prod
from derivation import lp, simple, need, maximal, derivation, bits
import json


def invariant_factors(A):
    """Positive Smith pivots. Every operation is a swap, sign flip or
    addition of an integer multiple of another row or column."""
    a = [list(r) for r in A]
    out = []
    while a and a[0]:
        nz = [(abs(v), i, j) for i, r in enumerate(a) for j, v in enumerate(r) if v]
        if not nz:
            break
        _, i, j = min(nz)
        a[0], a[i] = a[i], a[0]
        for r in a:
            r[0], r[j] = r[j], r[0]
        if a[0][0] < 0:
            a[0] = [-v for v in a[0]]
        d = a[0][0]
        for i in range(1, len(a)):
            q = a[i][0] // d
            if q:
                a[i] = [x - q * y for x, y in zip(a[i], a[0])]
        if any(r[0] for r in a[1:]):
            continue
        for j in range(1, len(a[0])):
            q = a[0][j] // d
            if q:
                for r in a:
                    r[j] -= q * r[0]
        if any(a[0][1:]):
            continue
        row = next((r for r in a[1:] if any(v % d for v in r)), None)
        if row is not None:
            a[0] = [x + y for x, y in zip(a[0], row)]
            continue
        out.append(d)
        a = [r[1:] for r in a[1:]]
    need(all(y % x == 0 for x, y in zip(out, out[1:])), "noncanonical")
    return out


def name(e):
    return "".join(str(v.bit_length() - 1) for v in bits(e))


def names(E):
    return sorted(map(name, E))


def parse(s):
    return tuple(sorted(sum(1 << int(i) for i in w) for w in s.split()))


pairs = simple(6, 2)
triples = simple(6, 3)


def topology(U):
    # Contract the tree of oriented edges from 0. Coordinates of the
    # triangle boundary in the cycle basis are the other ten edge entries.
    W = [u for u in pairs if not u & 1]

    def sign(e, u):
        if e & u != e:
            return 0
        x = u ^ e
        return -1 if (u & (x - 1)).bit_count() == 1 else 1

    d = invariant_factors([[sign(e, u) for u in U] for e in W])
    return dict(h1=10 - len(d), h2=len(U) - len(d), torsion=[i for i in d if i > 1])


def signed(n, U):
    A = [[int(u >> i & 1) for u in U] for i in range(n)]
    B = [r + [1] for r in A]
    d, e = map(invariant_factors, (A, B))
    if len(e) > len(d):
        return 0
    need(prod(d) % prod(e) == 0, "bad divisor")
    return prod(d) // prod(e)


def collapsible(U):
    E = set(pairs)
    T = set(U)
    while T:
        R = {e: [u for u in T if e & u == e] for e in E}
        p = next((e for e, s in R.items() if len(s) == 1), None)
        if p is None:
            return False
        E.remove(p)
        T.remove(R[p][0])
    return len(E) == 5


def table():
    M = []
    for a in permutations(range(6)):
        M.append({u: sum(1 << a[v.bit_length() - 1] for v in bits(u)) for u in triples})
    return M


def orbits():
    M = table()
    seen = set()
    for L in product(*[(0, u, 63 ^ u) for u in triples if u & 1]):
        E = tuple(sorted(filter(None, L)))
        if E in seen:
            continue
        O = {tuple(sorted(z[u] for u in E)) for z in M}
        need(not (O & seen) and 720 % len(O) == 0, "partial orbit")
        seen.update(O)
        yield min(O), len(O)
    need(len(seen) == 3**10, "incomplete")


def enumerate_six():
    out = []
    checked = 0
    classes = 0
    for U, w in orbits():
        checked += w
        classes += 1
        F = maximal(pairs + U)
        p, _, q = lp(F)
        if p != 2:
            continue
        need(all(e.bit_count() == 3 for e, v in q.items() if v), "nontight")
        D = derivation(F)
        need(D["integer"] == 3 and D["derivative"] == dict(exp="4", denominator=1), "wrong derivative")
        out.append(
            dict(
                faces=names(U),
                orbit=w,
                signed_order=signed(6, U),
                cohomology=topology(U),
                collapses=collapsible(U),
                cover={name(e): str(v) for e, v in q.items() if v},
            )
        )

    def group(key):
        items = Counter()
        size = Counter()
        for z in out:
            a = str(key(z))
            items[a] += 1
            size[a] += z["orbit"]
        return {s: [items[s], size[s]] for s in items}

    return dict(
        checked=checked,
        classes=classes,
        examples=sum(z["orbit"] for z in out),
        orbits=len(out),
        by_order=group(lambda z: z["signed_order"]),
        by_number=group(lambda z: len(z["faces"])),
        by_top=group(lambda z: tuple(z["cohomology"][s] for s in ("h1", "h2", "torsion"))),
        collapsible=group(lambda z: z["collapses"]),
        records=out,
    )


def simplex_check():
    X = parse("012 013 235 234 145 024 134 125 035 045")
    need(all(sum(e & u == e for u in X) == 2 for e in pairs), "two triangles per edge")
    D = parse("012 235 145")
    M = parse("125")[0]
    need(set(D) <= set(X) and M in X, "signed supports")
    need(all(sum(bool(e & u) for u in D) - int(bool(e & M)) == 1 for e in bits(63)), "signed cover")
    need(all(63 ^ u not in X for u in X), "pair")
    need(signed(6, X) == 1 and topology(X) == dict(h1=0, h2=0, torsion=[2]), "homology")
    P = simple(4, 3) + tuple(u << 4 for u in simple(5, 3))
    need(signed(9, P) == 3, "3-torsion")
    return dict(six=names(X), incidence=1, topology=topology(X), nine_order=3)


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--all", action="store_true")
    o = p.parse_args()
    Z = enumerate_six()
    if not o.all:
        Z.pop("records")
    print(json.dumps(Z, sort_keys=True))
