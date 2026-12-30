"""Reachability, common-code witnesses, no assumptions about memory labels."""

from collections import Counter, defaultdict, deque
from itertools import product
from math import prod
from model import ALL, BITS, STAR, initial, commands, physical, read, replace, raw_at, index, intended
from parity import need, polar


def graph(sizes, start, step, readout):
    inputs = commands(sizes)
    todo = deque([(initial(sizes), start)])
    seen = set(todo)
    R = defaultdict(set)
    trans = {}
    count = 0
    while todo:
        c, q = todo.popleft()
        need(readout(q) == index(c), ("wrong output", q, c))
        R[c].add(q)
        for u in inputs:
            nxt = physical(c, u)
            if nxt is None:
                continue
            count += 1
            if (q, u) not in trans:
                trans[q, u] = step(q, u)
            v = trans[q, u]
            if (nxt, v) not in seen:
                todo.append((nxt, v))
                seen.add((nxt, v))
    need(len(R) == prod(sizes) * 3 ** len(sizes), "physical reachability")
    return dict(R), count, trans


def inspect(R, sizes, edge=None, retain=True, strict=False):
    prices = defaultdict(set)
    alphabet = defaultdict(lambda: [set() for _ in sizes])
    D = defaultdict(set)
    bad = set()
    fails = set()
    holes = set()
    hist = Counter()
    for c, Q in R.items():
        m = index(c)
        v = raw_at(c)
        prices[m].update(Q)
        hist[len(Q)] += 1
        for q in Q:
            for i, s in enumerate(v):
                if s in BITS:
                    alphabet[q][i].add(s)
        co = {}
        for i, s in enumerate(v):
            if s != STAR:
                continue
            for a in BITS:
                U = Q & R[replace(c, i, (m[i], a))]
                if retain:
                    need(U, ("lost branch", c, i, a))
                for q in U:
                    need((q, i) not in co, "ambiguous partner")
                    co[q, i] = a
        if v[0] == v[1] == STAR and edge is not None:
            found = {(co[q, 0], co[q, 1]) for q in Q if (q, 0) in co and (q, 1) in co}
            want = {(s, s ^ edge[m[0]][m[1]]) for s in BITS}
            need(found == want, ("incorrect pairing", c, found, want))
            D[m[:2]].update(s ^ t for s, t in found)
            if len(sizes) == 3 and v[2] == STAR:
                for q in Q:
                    if (q, 2) in co and not ((q, 0) in co and (q, 1) in co):
                        bad.add(m)
                        fails.add(q)
                        holes.update((q, d) for d in (0, 1) if (q, d) not in co)
    need(
        all(len(S) <= 1 for signs in alphabet.values() for S in signs), "failed readout on a common test"
    )
    if strict:
        need(not bad, "private partner")
    need(
        len(prices) == prod(sizes) and sum(map(len, prices.values())) == len(alphabet),
        "index separation",
    )
    if edge is not None:
        need(len(D) == prod(sizes[:2]) and all(len(a) == 1 for a in D.values()), "edge transport")
    return (
        dict(
            cuts=len(R),
            codes=len(alphabet),
            pairs=sum(map(len, R.values())),
            width=max(hist),
            cut_histogram=sorted(hist.items()),
            mode_costs=sorted(Counter(map(len, prices.values())).items()),
            bad=len(bad),
            failures=len(fails),
            missing=len(holes),
        ),
        bad,
    )


def replay(M, edge=None, retain=True, strict=False):
    R, count, table = graph(M.sizes, M.start, M.step, read)
    for c, S in R.items():
        exp = set(intended(M, c))
        need(exp == S, ("different relation", c, exp - S, S - exp))
    data, bad = inspect(R, M.sizes, edge, retain, strict)
    if hasattr(M, "rects"):
        m, n, z = M.sizes
        need(
            bad
            == {
                (i, j, k)
                for i, j, k in product(range(m), range(n), range(z))
                if i not in M.rects[k][0] or j not in M.rects[k][1]
            },
            "failure locus",
        )
        theta = sum(n * len(I) + m * len(J) for I, J in M.rects)
        need(
            data["codes"] == 17 * m * n * z - 3 * theta
            and data["width"] == 3
            and data["missing"] == 2 * m * n * z - theta
            and data["bad"] == data["failures"],
            "rectangle price/width",
        )
    if len(M.sizes) == 3 and edge is not None and data["width"] <= 3:
        from marks import extract

        ids = {q: i for i, q in enumerate(set().union(*R.values()))}
        view = extract({c: set(ids[q] for q in C) for c, C in R.items()}, edge, M.sizes[2])
        for field, key in [("lower", "codes"), ("missing", "missing"), ("bad", "bad")]:
            lower = sum(s[field] for s in view)
            need(
                lower <= data[key] and (not hasattr(M, "rects") or lower == data[key]), "extracted bound"
            )
        data["sections"] = view
    data.update(legal_updates=count, machine_updates=len(table))
    return data
