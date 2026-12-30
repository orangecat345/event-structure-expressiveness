"""Cross-check the arithmetic, integer encoding, physical inputs and rank inverse."""

from itertools import product, combinations_with_replacement
from math import prod
from random import Random
from price import exact, general, need, all_matchings, table_cost, bounds, parity
from palette import palette, E, START
from cycle import flags
from codec import Controller, Parity, Pair


def prices():
    profiles = 0
    for n in range(1, 10):
        for types in combinations_with_replacement((0, 1, 3, 7), n):
            z = exact(types)
            B = [b - 1 for b in z["alphabet"]]
            t = tuple(i for i, d in enumerate(z["degrees"]) if d > 1)
            best = min(table_cost(B, z["degrees"], m) for m in all_matchings(t))
            need(z["codes"] == best, "bad cutoff")
            profiles += 1
    seen = []
    segments = []
    for n in range(1, 41):
        v = exact([0] * n)
        q = 2801 ** (n // 2) * 53 ** (n % 2)
        need(v["codes"] == min(q, parity([52] * n)), "homogeneous")
        need(exact([0] * n, True)["codes"] == parity([52] * n), "base")
        if v["bits"] < v["independent_bits"]:
            seen.append(n)
        if v["bits"] < (q - 1).bit_length():
            segments.append(n)
    need((seen[0], segments[0]) == (11, 18), "first bit changes")
    return dict(
        profiles=profiles,
        first_bit=[seen[0], segments[0]],
        corners=bounds(),
        examples=[exact([0] * n) for n in (2, 3, 4, 5, 11, 18)],
    )


def rank_small():
    cases = 0
    rows = 0
    codes = 0
    for n in range(0, 6):
        for B in product((1, 2, 3), repeat=n):
            C = Parity(B)
            pre = {}
            for w in product(*(range(b + 1) for b in B)):
                q = C.encode(w)
                pre[q] = pre.get(q, 0) + 1
                t, p = C.unrank(q)
                need(t == tuple(x or 1 for x in w) and p == w.count(0) % 2, "rank inverse")
                rows += 1
            need(set(pre) == set(range(C.n)), "unused code")
            for q, k in pre.items():
                w, p = C.unrank(q)
                need(k == 1 << max(0, w.count(1) - 1), "fiber size")
            cases += 1
            codes += len(pre)
    return dict(cases=cases, labels=rows, codes=codes)


def check_pairs():
    # Every local alphabet pair, including axes where a separate mixed label is impossible.
    counts = 0
    rows = 0
    arrows = 0
    for a, b in product(range(8), repeat=2):
        which = [palette(a), palette(b)]
        T = Controller((a, b))
        codes = set()
        for i, U in enumerate(which[0].D):
            for j, V in enumerate(which[1].D):
                row = [i, j]
                q = T.encode(row)
                codes.add(q)
                need(T.read(q) == (which[0].O[i], which[1].O[j]), "readout")
                for k, D in enumerate((U, V)):
                    for u, t in D.items():
                        dest = row[:]
                        dest[k] = t
                        need(T.step(q, k, u) == T.encode(dest), "transition")
                        arrows += 1
                rows += 1
        need(codes == set(range(T.n)), "pair incomplete")
        counts += 1
    return dict(profiles=counts, labels=rows, updates=arrows)


def sample(masks, base=False, rounds=1, seed=71):
    rng = Random(seed)
    T = Controller(masks, base)

    def output(x, m):
        return flags(x) + (x[0] & m,) + ((int(not x[1]),) if base else ())

    n = len(masks)
    cuts = [START] * n
    row = [p.start for p in T.axes]
    q = T.start
    check = 0
    moves = 0

    def step(j, a):
        nonlocal check, q, moves
        y = E[cuts[j]][a]
        need(y in T.axes[j].cuts, "illegal path")
        q = T.step(q, j, a)
        cuts[j] = y
        row[j] = T.axes[j].id[y]
        need(
            T.encode(row) == q and T.read(q) == tuple(output(x, m) for x, m in zip(cuts, masks)),
            "history leaked",
        )
        check = (check * 1000003 + q) % 1000000007
        moves += 1

    for turn in range(rounds):
        # Random interleaving of complete rounds, including early registration in full mode.
        todo = set(range(n))
        published = set()
        while todo:
            j = rng.choice(sorted(todo))
            x = cuts[j]
            choices = [a for a, y in E[x].items() if y in T.axes[j].cuts]
            a = rng.choice(choices)
            step(j, a)
            if a == 11:
                published.add(j)
            if j in published and not cuts[j][1]:
                todo.remove(j)
    # Test arbitrary represented dense codes, without selecting legal histories.
    for _ in range(220):
        tag = rng.randrange(T.n)
        X = [None] * n
        from codec import unpack

        for k, (I, H) in enumerate(T.segments):
            val = unpack(T.bases, tag)[k]
            if isinstance(H, Pair):
                w = rng.choice(H.options(val))
            else:
                w, p = H.unrank(val)
                w = list(w)
                free = [j for j, x in enumerate(w) if x == 1]
                if free:
                    for j in free[1:]:
                        if rng.randrange(2):
                            w[j] = 0
                            p ^= 1
                    w[free[0]] = 1 - p
            for j, x in zip(I, w):
                X[j] = x
        need(T.encode(X) == tag and T.read(tag) == tuple(a.O[x] for a, x in zip(T.axes, X)), "unrank")
        i = rng.randrange(n)
        for u, y in T.axes[i].D[X[i]].items():
            goal = X[:]
            goal[i] = y
            need(T.step(tag, i, u) == T.encode(goal), "dense successor")
    return dict(n=n, mask=masks, base=base, codes=T.n, updates=moves, check=check)


def paths():
    return [
        sample(M, b, 5, 31 + i)
        for i, (M, b) in enumerate(
            [
                ([0] * 3, True),
                ([0] * 5, True),
                ([0] * 3, False),
                ([3, 1, 2, 0], False),
                ([1, 7, 2, 3], False),
                ([1, 2, 3, 4, 5], False),
                ([0] * 11, False),
                ([7] * 18, False),
                ([0, 1, 7, 6] * 11, False),
            ]
        )
    ]
