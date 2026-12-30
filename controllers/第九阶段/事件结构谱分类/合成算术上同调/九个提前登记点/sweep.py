"""Reproduce both prices for every lift. Aggregate counts are weighted by
the sizes of disjoint named base orbits, never by the number of centre choices."""

from lift import need
from bill import allocation, basic, unsafe
from sources import choices
from constraints import bases, details, reduce_edges
from machine import controller, full
from patches import Patch, patched, setup
from domain272 import base_choices, direct_options, explicit_plan
from collections import defaultdict, Counter
from itertools import combinations, product
from math import prod
from color import color, atoms
import hashlib


def signs(B, axis, controls):
    n = axis.n
    need(set(axis.options) == direct_options(axis.A, n), "independent enumeration")
    group = {}
    edits = set()
    original = len(controls.M)
    for no, s in enumerate(axis.options):
        extra = allocation(axis.target, *s)[0]
        price = sum(extra)
        need((extra[0] == 0 or extra[1] == 0) and price <= 2, "unexpected branch")
        need(axis.reachable(*s) == (price == 0), "alternate price check")
        edits.update(e for e in controls.check(s) if e[0] < original)
        F = axis.forbidden(*s)
        if F not in group:
            Y = reduce_edges(e for e in F if not any(h <= e for h in B))
            group[F] = Y, Counter(), {}
        cond = (price, max(map(len, s)) == 1)
        group[F][1][cond] += 1
        group[F][2][cond] = no
    Q = defaultdict(Counter)
    W = defaultdict(dict)
    for E, H, options in group.values():
        Q[E] += H
        W[E].update(options)
    return Q, W, edits


def valid(edges):
    q, d, S = color(edges)
    if d == 0:
        need(any(len(h) == 1 for h in edges), "need unary obstruction")
        return 0, [], []
    need(q == d and S[0] == "clique", "gap between lower and upper")
    _, clique, c = S
    cl = [frozenset(b) for b in combinations(clique, 2)]
    need(len(set(clique)) == q and all(e in edges for e in cl), "clique")
    left = ((1 << 44) - 1) ^ sum(c)
    c = (c[0] | left,) + c[1:]
    need(sorted(y for w in c for y in atoms(w)) == list(range(44)), "assignment")
    b = [set(atoms(w)) for w in c]
    need(not any(f <= g for f in edges for g in b), "bad coloring")
    return q, clique, [sorted(y) for y in b]


def serial(a):
    return [[*k, n] for k, n in sorted(a.items())]


def one(b, A):
    E, a = basic(A)
    n = b["named"]
    H, J, _ = details(b, A)
    O, _, _ = choices(A)
    R = [sorted(unsafe(A, O, z)) for z in J]
    need(R == [[], [], [51, 195]], "sharing exception")
    for z in J:
        need(all(len(w) <= 2 for w in z.triggers), "high activation")
    rb = base_choices(A)
    need((rb["winners"] != 0) == (len(E) == 0), "base price")
    M, D = setup(A, E)
    rows = [signs(H, x, Patch(M, D, x)) for x in J]
    need(all(not p[2] & q[2] for p, q in combinations(rows, 2)), "edits overlap")
    totals = Counter()
    witness = {}
    h = hashlib.sha256()
    spread = 0
    cells = 0
    for items in product(*(row[0].items() for row in rows)):
        Q = tuple(f for f, c in items)
        edges = H + sum([list(f) for f in Q], [])
        d, lowerQ, parts = valid(edges)
        cells += 1
        h.update(str((lowerQ, parts)).encode("ascii"))
        spread = max(spread, sum(max(p for p, y in t) - min(p for p, y in t) for _, t in items))
        for line in product(*(c.items() for _, c in items)):
            y = 51 + len(E) + sum(k[0] for k, v in line)
            simple = all(k[1] for k, v in line)
            mult = prod(v for k, v in line)
            totals[y, d, simple] += mult
            if (y, d, simple) not in witness:
                indices = [row[1][f][k] for row, f, (k, v) in zip(rows, Q, line)]
                T = [x.options[j] for x, j in zip(J, indices)]
                C, table = patched(A, E, J, T)
                need(len(C) == y, "wrong reachable cost")
                # Two independent constructions must both achieve the price.
                need(controller(C, full) is not None, "direct assignment")
                for color_class in parts:
                    need(explicit_plan(A, T, color_class) is not None, "direct class closure")
                for z in combinations(lowerQ, 2):
                    need(explicit_plan(A, T, z) is None, "spurious clique edge")
                if d == 0:
                    need(explicit_plan(A, T, [36]) is None, "unary")
                witness[y, d, simple] = [indices, len(table), sum(map(len, C))]
    counts = [len(x.options) for x in J]
    need(spread == 2 and sum(totals.values()) == prod(counts), "wrong counts")
    # Recheck both marginal totals independently. Sum by local cost before
    # considering the assignment of demanded supports to pure partitions.
    cum = Counter({a["price"]: 1})
    for x in J:
        pc = Counter(sum(allocation(x.target, *s)[0]) for s in x.options)
        nxt = Counter()
        for y, k in cum.items():
            for w, z in pc.items():
                nxt[y + w] += k * z
        cum = nxt
    need(
        all(v == sum(m for (y0, d, s), m in totals.items() if y0 == y) for y, v in cum.items())
        and sum(cum.values()) == sum(totals.values()),
        "marginal cost",
    )
    return totals, dict(
        centre=b["centre"],
        mask=b["mask"],
        named=n,
        options=counts,
        base=a,
        entry=rb,
        base_d=b["directions"],
        compressed=cells,
        hash_cliques_and_colors=h.hexdigest(),
        activations=[sorted([sorted(w) for w in x.triggers if len(w) > 1]) for x in J],
        lifts=serial(totals),
        witnesses=serial(witness),
    )


def census():
    totals = Counter()
    base = Counter()
    rows = []
    states = Counter()
    for i, (b, A) in enumerate(bases()):
        if i % 10 == 0:
            print("FULL DOMAIN", i + 1, "of 52", flush=True)
        counts, info = one(b, A)
        base[info["base"]["price"], info["base_d"] or 0] += b["named"]
        rows.append(info)
        for (p, d, h), t in counts.items():
            totals[p, d, h] += b["named"] * t
            states[p] += b["named"] * t
    mass = sum(sum(r["options"]) for r in rows)
    cells = sum(r["compressed"] for r in rows)
    need(
        states == {51: 574668, 52: 2077854, 53: 2213874, 54: 1427868, 55: 875448, 56: 244350, 57: 13680},
        "price distribution",
    )
    need(mass == 137817 and cells == 140504 and sum(totals.values()) == 7427742, "coverage")
    return dict(
        named=sum(totals.values()),
        local=mass,
        cells=cells,
        base=serial(base),
        prices=serial(totals),
        examples=sum(len(r["witnesses"]) for r in rows),
        records=rows,
    )
