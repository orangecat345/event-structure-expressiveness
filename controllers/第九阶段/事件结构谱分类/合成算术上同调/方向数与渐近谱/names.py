"""Expand a capacity allocation into a uniform map of named vertices.
No event controllers must be enumerated to validate the pullback condition.
Use --names to print the actual table for the example, not just its digest."""

from itertools import combinations, product
from collections import defaultdict, Counter
from hashlib import sha256
import json
from capacity import need, optimal, check_plan, family


def encode(Y):
    return sha256(json.dumps(Y, separators=(",", ":")).encode("ascii")).hexdigest()


def digits(x, base, d):
    out = [0] * d
    for i in reversed(range(d)):
        x, out[i] = divmod(x, base)
    need(x == 0, "outside alphabet")
    return tuple(out)


def numeral(seq, b):
    a = 0
    for z in seq:
        a = b * a + z
    return a


def check_dimensions(Q, groups):
    for i, n in enumerate(Q):
        need(
            n == len(groups[i]) and all(sum(g) == i and all(j > 0 for j in g) for g in groups[i]),
            "target factorization",
        )
    return True


def make_rows(P, Q, h, k, t, plan, groups):
    check_dimensions(Q, groups)
    check_plan(P, Q, h, t, plan)
    b = h * k
    for d, s, offset, e, j in plan:
        orbit = groups[e][j % Q[e]]
        tag = (j // Q[e], e, j % Q[e])
        # Every entry below is an actual vertex, including the unused
        # lower k-ary digits of the block labels fixed by the prefix.
        fixed = digits(offset // h ** min(d, e), h, max(0, d - e))
        for u in product(range(k), repeat=len(fixed)):
            pre = tuple(k * p + v for p, v in zip(fixed, u))
            for tail in product(range(b), repeat=min(d, e)):
                tmp = (0,) * max(0, e - d) + tail
                y = []
                for z in orbit:
                    y.append(numeral(tmp[:z], b))
                    tmp = tmp[z:]
                need(not tmp, "wrong length")
                yield (d, s, pre + tail, tag, tuple(y))


def verify_rows(P, Q, h, k, t, groups, table, expand=False):
    """Read the table without its partition. Each coordinate of a
    non-constant (>k) source projection must be a function of one
    target coordinate for this construction. Also test maximal faces
    of selected small targets directly when requested."""
    b = h * k
    check_dimensions(Q, groups)
    X = set()
    data = defaultdict(list)
    for d, s, x, name, y in table:
        r, e, j = name
        need(
            0 <= d < len(P) and 0 <= s < P[d] and len(x) == d and all(0 <= z < b for z in x),
            "bad source",
        )
        code = (d, s, tuple(x))
        need(code not in X, "repeated source")
        X.add(code)
        need(0 <= r < t and 0 <= e < len(Q) and 0 <= j < Q[e], "bad external tag")
        G = groups[e][j]
        need(len(G) == len(y) and all(0 <= z < b**l for l, z in zip(G, y)), "bad target")
        data[r, e, j].append((d, s, x, y))
    need(len(X) == sum(b**i * n for i, n in enumerate(P)), "unassigned vertices")
    full = 0
    deps = Counter()
    for (r, e, j), rows in data.items():
        D = {(d, s) for d, s, x, y in rows}
        need(len(D) == 1, "two source components")
        d, s = next(iter(D))
        g = groups[e][j]
        for i in range(d):
            if len({x[i] for _, _, x, _ in rows}) <= k:
                deps["small"] += 1
                continue

            def factor(c):
                rule = {}
                for _, _, x, y in rows:
                    if rule.setdefault(y[c], x[i]) != x[i]:
                        return False
                return True

            need(any(factor(c) for c in range(len(g))), "missing coordinate rule")
            deps["unary"] += 1
        if not expand:
            continue
        # Inverse of a k-box. Build the index by image words only.
        B = defaultdict(list)
        for _, _, x, y in rows:
            B[tuple(y)].append(x)
        for F in product(*(combinations(range(b**c), k) for c in g)):
            A = [x for z in product(*F) for x in B.get(z, ())]
            need(all(len({x[i] for x in A}) <= k for i in range(d)), "forbidden pullback")
            full += 1
    return dict(
        vertices=len(X),
        used_tags=len(data),
        all_tags=t * sum(Q),
        maximal_faces=full,
        dependencies=dict(deps),
        sha256=encode(table),
    )


def lift(P, Q, h, k, groups=None, expand=False, rows=False):
    if groups is None:
        groups = [[(() if i == 0 else (i,))] * n for i, n in enumerate(Q)]
    Z = optimal(P, Q, h, True)
    t = Z["tags"]
    R = list(make_rows(P, Q, h, k, t, Z["plan"], groups))
    result = dict(k=k, h=h, P=P, Q=Q, labels=t, **verify_rows(P, Q, h, k, t, groups, R, expand))
    if rows:
        result["map"] = R
    return result


def power_case(n, rows=False, expand=False):
    P, Q, t = family(2, 2, n)
    groups = [[((2,) * (i // 2))] * v for i, v in enumerate(Q)]
    z = lift(P, Q, 2, 2, groups, expand, rows)
    need(z["labels"] == t, "unexpected price")
    return z


def examples():
    A = [power_case(n, False, n <= 2) for n in (1, 2, 3)]
    # Unequal alphabets, with and without a component of excessive height.
    B = [
        lift((0, 2, 1), (2, 0, 1), 2, 3, expand=True),
        lift((1, 2), (1, 0, 2), 3, 2, expand=True),
        lift((0, 1, 0, 1), (0, 1, 0, 1), 2, 2, [[], [(1,)], [], [(2, 1)]], True),
        lift((0, 4), (4, 0, 1), 3, 2, [[()] * 4, [], [(1, 1)]], True),
    ]
    return dict(powers=A, mixed=B)


def literal_test():
    """All maps on tiny disjoint unions against minimal nonfaces.
    This oracle does not use active coordinates, weights or allocation."""

    def vertices(R):
        return [
            (d, j, w) for d, n in enumerate(R) for j in range(n) for w in product(range(4), repeat=d)
        ]

    def face(z):
        (d, j, _) = z[0]
        return all(r == d and s == j for r, s, _ in z) and all(
            len({w[i] for _, _, w in z}) <= 2 for i in range(d)
        )

    a = b = 0
    for p, q in product(((1,), (2,), (3,), (0, 1), (1, 1), (2, 1)), repeat=2):
        X, Y = vertices(p), vertices(q)
        I = list(range(len(X)))
        E = [
            s
            for r in (2, 3)
            for s in combinations(I, r)
            if not face([X[i] for i in s])
            and all(face([X[i] for i in g]) for g in combinations(s, r - 1))
        ]
        ok = False
        for v in product(Y, repeat=len(X)):
            b += 1
            if all(not face([v[i] for i in e]) for e in E):
                ok = True
                break
        need(ok == (optimal(p, q, 2)["tags"] == 1), "literal test")
        a += 1
    return dict(pairs=a, maps_tested=b)


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--copies", type=int, default=1, choices=(1, 2, 3))
    cli.add_argument("--names", action="store_true")
    args = cli.parse_args()
    print(json.dumps(power_case(args.copies, args.names, args.copies <= 2), sort_keys=True))
