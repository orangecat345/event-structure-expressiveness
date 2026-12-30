"""Reference computations, including a counterexample to scalar scoring."""

from collections import Counter
from itertools import product
from parity import (
    BITS,
    need,
    rows,
    parse,
    change,
    norm,
    dims,
    odd,
    polar,
    rho,
    report,
    best,
    subsets,
    direct,
    score,
    shape,
    matrices,
    combine,
    fibers,
    rectangles,
    undominated,
    tensor_profile,
    frontier,
    power,
)
from model import Pair, Product, Three, Aligned, Baseline, flat, read
from check import replay, graph, inspect
from marks import choose

TRADE = "00000/00001/00010/00100"
TWIST = "00/01"


def examples():
    simple = parse("01/10")
    m0 = [replay(M, simple, strict=True) for M in (flat(simple), Three(simple), Product(simple))]
    need([(p["width"], p["codes"]) for p in m0] == [(2, 112), (3, 88), (4, 64)], "flat tariff")
    D = parse(TWIST)
    m1 = [replay(M, D) for M in (Pair(D), Three(D), Product(D))]
    need([(p["width"], p["codes"]) for p in m1] == [(2, 16), (3, 100), (4, 64)], "nonzero tariff")
    b = replay(Baseline((2, 2, 2)), retain=False)
    need((b["codes"], b["width"]) == (64, 1), "empty contract")
    return dict(flat=m0, twisted=m1, without_retention=b)


def trade():
    D = parse(TRADE)
    c = best(D, True)
    g = best(D)
    results = [replay(Three(D, sequence=seq), D) for seq in ((c, c), (g, c), (g, g))]
    goal = [(v["codes"], v["bad"], v["missing"]) for v in results]
    need(frontier(D) == goal == [(512, 24, 24), (515, 23, 25), (518, 22, 26)], "Pareto")
    return dict(matrix=report(D), shape=shape(D), frontier=goal, controllers=results)


def reject(f, why):
    try:
        f()
    except ValueError as e:
        need(why in str(e), "unexpected reason " + str(e))
        return why
    raise ValueError("negative control accepted: " + why)


def faults():
    D = parse(TWIST)
    M = Three(D)
    R, _, _ = graph(M.sizes, M.start, M.step, read)
    B = Baseline((2, 2, 2))
    S, _, _ = graph(B.sizes, B.start, B.step, read)
    return [
        reject(lambda: inspect(R, M.sizes, D, strict=True), "private partner"),
        reject(lambda: inspect(R, M.sizes, parse("00/00")), "incorrect pairing"),
        reject(lambda: inspect(S, B.sizes), "lost branch"),
        reject(lambda: flat(D), "unbalanced"),
        reject(lambda: Three(D, sequence=(best(D),)), "one rectangle"),
        reject(lambda: graph(M.sizes, M.start, lambda q, u: q, read), "wrong output"),
    ]


def controllers():
    groups = Counter()
    trials = visits = steps = 0

    def run(name, M, D, price, w, strict=False):
        nonlocal trials, visits, steps
        result = replay(M, D, strict=strict)
        need(result["codes"] == price and result["width"] == w, "unexpected controller size or width")
        trials += 1
        visits += result["pairs"]
        steps += result["legal_updates"]
        groups[name] += 1

    for D in matrices(2, 2):
        run("pair", Pair(D), D, 16, 2)
        run("product", Product(D), D, 64, 4, True)
        if not odd(D):
            run("two", flat(D), D, 112, 2, True)
        choices = list(direct(D))
        for i, rec in enumerate(choices):
            r = choices[(i + 1) % len(choices)]
            value = sum(68 - 6 * (len(I) + len(J)) for I, J in (rec, r))
            run("three", Three(D, sequence=(rec, r)), D, value, 3, not odd(D) and value == 88)
    for spec in ["001/101", "100/010/001", "000/000/001", "01/01/11"]:
        D = parse(spec)
        m, n = dims(D)
        run("pair", Pair(D), D, 4 * m * n, 2)
        run("irregular", Three(D, 3), D, (17 * m * n - 3 * score(*best(D), m, n)[1]) * 3, 3)
    for h in (3, 4, 5):
        signs = tuple((i % 2, int(i % 3 == 0)) for i in range(h))
        D = change(parse("00/00"), *signs[:2])
        run("many", Aligned(signs), D, (2 ** (h + 1) - 2) * 2**h, 2, True)
    return dict(trials=trials, systems=groups, reachable_pairs=visits, enabled_updates=steps)


def graph_tests():
    evidence = []
    for m, n in [(2, 2), (2, 3), (3, 2), (3, 3)]:
        hist = Counter()
        orbits = Counter()
        for D in matrices(m, n):
            V = norm(D)
            orbits[tuple(rows(V))] += 1
            polar(D, *best(D))
            need(
                all(
                    not any(norm(change(D, a, b))[0]) and norm(change(D, a, b)) == V
                    for a in product(BITS, repeat=m)
                    for b in product(BITS, repeat=n)
                ),
                "gauge invariance",
            )
            T = tuple(undominated((len(I), len(J)) for I, J in direct(D)))
            need(T == shape(D) and rho(D) == max(i * j for i, j in T), "four-edge reconstruction")
            need((rho(D) == m * n) == (not odd(D)), "zero class")
            hist[rho(D)] += 1
        need(
            len(orbits) == 1 << ((m - 1) * (n - 1)) and set(orbits.values()) == {1 << (m + n - 1)},
            "dimension",
        )
        evidence.append(dict(m=m, n=n, orbits=len(orbits), hist=hist))
    tri = 0
    for A, B, C in product(matrices(2, 2), repeat=3):
        if any(A[i][j] ^ B[i][k] ^ C[j][k] for i, j, k in product(BITS, repeat=3)):
            continue
        tri += 1
        a = tuple(B[i][0] for i in BITS)
        b = tuple(C[j][0] for j in BITS)
        c = tuple(A[0][0] ^ B[0][k] ^ b[0] for k in BITS)
        need(
            not any(
                A[i][j] ^ a[i] ^ b[j] or B[i][k] ^ a[i] ^ c[k] or C[j][k] ^ b[j] ^ c[k]
                for i, j, k in product(BITS, repeat=3)
            ),
            "filled triangles",
        )
    need(tri == 32, "triangle count")
    return dict(edges=evidence, triangle_solutions=tri)


def product_tests():
    count = 0
    for D, E in product(matrices(2, 2), repeat=2):
        U = combine(D, E)
        need(tensor_profile(shape(D), shape(E)) == shape(U) and rho(U) == rho(D) * rho(E), "XOR")
        for A, B in direct(U):
            fibers(D, E, A, B)
            count += 1
    base = parse(TWIST)
    Walsh = base
    for k in range(1, 5):
        if k > 1:
            Walsh = combine(Walsh, base)
        need(rho(Walsh) == 2 ** k and power(Walsh, 1) == dict(power(base, k), power=1), "Walsh")
    D = parse(TRADE)
    b = shape(D)
    X = ((1, 1),)
    for k in range(1, 24):
        X = tensor_profile(b, X)
        out = power(D, k, 2)
        need(
            2 * (17 * 20**k - 3 * max(i * (5**k) + j * (4**k) for i, j in X)) == out["min_codes"],
            "weighted powers",
        )
    return dict(
        products=256,
        checked_fibers=count,
        Walsh_orders=4,
        powers=23,
        tariffs=[power(D, k) for k in (1, 2, 5, 20)],
    )


def policies():
    s0, s1, f, e = ({0}, {1}, {0, 1}, set())
    x = [((f, e), (s0, e)), ((s0, e), (f, e))]
    y = [((s0, e), (s1, e)), ((s1, e), (s0, e))]
    need(choose(x, y) == (([1, 0], None), "row"), "nonuniform row selector")
    need(choose(y, x) == ((None, [1, 0]), "column"), "nonuniform column selector")
    return ["common", "row", "column"]


if __name__ == "__main__":
    import json

    print(json.dumps(trade(), indent=2))
