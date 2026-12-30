"""Cross-check both constructions, solver orientations and rank inversion."""

from collections import Counter
from itertools import product
from copy import deepcopy
from audit import audit
from cost import checked, faces, minimum_layers
from decode import example, sharp, complete
from layered import cells, uniform, specs, graphs, triples, validate, make, fingerprint, diff, need
from pure import Closure, extract
from diamonds import plant, audit_map, hprime, bitpair, change
from program import environment, program, free
from pcontroller import premium, pure


def anti(T):
    G = [frozenset(U) for U in T["blocks"].values()]
    need(all(x and not any(x < y for y in G) for x in G), "nonmaximal")


def check_tables(S, prime=False, dense=False):
    n = S["n"]
    w = S["w"]
    if prime:
        G, T, I = plant(S)
        bound = G.validate()
        facts = dict(**bound, **I, **audit_map(G, T), base=hprime(S))
        L = pure(T)
        run = premium
        need(L["coloring"] == w + 1, "prime directions")
    else:
        T = make(S)
        facts = dict(**validate(T), **extract(T), free=fingerprint(free(T)), base=w * w + 3)
        L = Closure(T).proof(w, exhaust=dense and w <= 3)
        run = program
        need(L["coloring"] == w * (w - 1) + 1, "cyclic directions")
    anti(T)
    data = []
    cases = [
        (1, 1, "quiet"),
        (2, 1, "cycle"),
        (3, 2, "star"),
        (4, tuple(i % 4 + 1 for i in range(n)), "line"),
    ]
    if dense:
        cases.extend([(1, 1, "cycle"), (3, 1, "line"), (4, 2, "cycle"), (6, 3, "star")])
    for r, b, kind in cases:
        z = checked(S, r, b)
        J = run(T, environment(r, kind), z)
        p = audit(J)
        need(
            p["width"] == w and p["codes"] == r * len(T["blocks"]) + sum(z["loads"]) + z["paid"], "price"
        )
        data.append(dict(graph=kind, allocation=J["opt"], replay=p))
    return dict(facts=facts, display=L, runs=data), T


def both(pair, prime=False, dense=False):
    (A, T), (B, U) = [check_tables(S, prime, dense) for S in pair]
    need(A["display"] == B["display"], "different pure complex")
    need(A["facts"]["free"] == B["facts"]["free"], "free partition")
    delta = change(T, U) if prime else diff(T, U)
    return dict(one=A, two=B, delta=delta)


def corrupt():
    T = make(graphs()[0])
    Q = program(T, [{}], checked(T["spec"], 1))
    key = Q["reset"]
    samples = []
    for test in ["out", "swap", "claim", "missing", "quota"]:
        A = deepcopy(Q)
        f = A["codes"][key]
        if test == "out":
            f["bit"] ^= 1
        elif test == "swap":
            f["step"]["mark"] = key
        elif test == "claim":
            f["support"] = ["y*"]
        elif test == "missing":
            del f["step"]["back"]
        elif test == "quota":
            A["opt"]["loads"] = [2] * 6
        try:
            audit(A)
        except (KeyError, ValueError):
            samples.append(test)
        else:
            raise AssertionError("accepted " + test)
    return samples


def compact(n, w, K):
    V = sum((uniform(n, k) for k in K), ())
    results = []
    prices = Counter()
    for s in range(1 << len(V)):
        S = specs(n, w, V, [V[i] for i in cells(s)])
        R, T = check_tables(S)
        results.append([R["display"], [q["replay"]["sha256"] for q in R["runs"]]])
        prices[R["runs"][0]["replay"]["codes"]] += 1
    need(len({fingerprint(A) for A, _ in results}) == 1, "nonconstant")
    return dict(
        inputs=len(results),
        tables=4 * len(results),
        histogram=sorted(prices.items()),
        sha=fingerprint(results),
    )


def search():
    # Independent direct brute force: tuples of arbitrary faces, including
    # repetitions and the empty choice. The optimizing DP uses maximal ones.
    m = brute = 0
    for k in (2, 3):
        V = uniform(4, k)
        for u in range(1 << len(V)):
            S = specs(4, k, V, [V[i] for i in cells(u)])
            R = faces(S)
            for r in range(1, 4):
                A = [(1,) * 4, (r,) * 4, tuple(i % r + 1 for i in range(4))]
                B = list(dict.fromkeys(A))
                pairs = [checked(S, r, b) for b in B]
                val = [4] * len(B)
                for L in product(R, repeat=r):
                    count = [sum(x >> i & 1 for x in L) for i in range(4)]
                    for j, b in enumerate(B):
                        val[j] = min(val[j], sum(a < x for a, x in zip(count, b)))
                    brute += 1
                need(val == [d["paid"] for d in pairs], "brute cost")
                m += len(B)
    return dict(costs=m, lists=brute)


def gallery():
    D = [
        both(graphs(), False, True),
        both(triples(), False, True),
        both(bitpair(), True, True),
        both(triples(), True, True),
    ]
    need(
        [[z[t]["runs"][0]["replay"]["codes"] for t in ("one", "two")] for z in D]
        == [[16, 17], [21, 21], [32, 33], [182, 182]],
        "price transitions",
    )
    for j in (1, 3):
        need(
            D[j]["one"]["runs"][1]["replay"]["codes"] == D[j]["two"]["runs"][1]["replay"]["codes"] + 1,
            "two layers",
        )
        for q in (6, 7):
            need(
                D[j]["one"]["runs"][q]["replay"]["codes"] == D[j]["two"]["runs"][q]["replay"]["codes"],
                "equal layers",
            )
    return D


def mixed():
    data = []
    for n, w, v, u in [
        (1, 2, (), ()),
        (3, 3, (3, 5, 7), (5,)),
        (4, 4, (3, 7, 15), (3, 15)),
        (5, 5, (3, 7, 15, 31), (7, 15, 31)),
    ]:
        S = specs(n, w, v, u)
        R, T = check_tables(S)
        P, U = check_tables(S, True)
        need(
            [x["allocation"]["paid"] for x in R["runs"]] == [x["allocation"]["paid"] for x in P["runs"]],
            "mixed comparison",
        )
        data.append(dict(spec=S, finite=R, prime=P))
    return data


def inversion():
    A = [example(S) for S in (*graphs(), *triples(), specs(4, 4, [3, 7, 15], [3, 15]))]
    return dict(
        queries=A,
        extreme=[sharp(6, k) for k in (2, 3, 4)],
        thresholds=[[minimum_layers(S, b)["layers"] for b in range(1, 5)] for S in triples()],
        census=[complete(5, k) for k in (2, 3)],
    )
