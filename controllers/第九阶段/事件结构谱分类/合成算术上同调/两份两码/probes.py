"""Eight probes which are disjoint even on diagonal reuses."""

from pathlib import Path
import sys

LOC = Path(__file__).resolve().parent
sys.path.insert(1, str(LOC.parent / "两码与截面"))
from front import *

from directed import G, Pre, Passive, Term, paths, split, join, route, phys, named_paths
from cycle import ALL, incompatible, E


def probes():
    U = []
    for g in Pre:
        for target, w in paths(g):
            (h,) = set(target) & split
            (n,) = (z for f in Term if h in f and f != target for z in f if z != h)

            def src(x):
                x = list(x)
                for i in w:
                    x[i] += 1
                return tuple(x)

            p = src(h)
            need(p in g and {src(x) for x in target} <= set(g), "source of return")
            U.append((g, p, target, w, n))
    need(len(U) == len({u[1] for u in U}) == 8, "eight distinct starting points")
    return U


def check():
    U = probes()
    records = []
    tests = ends = 0
    for g, p, t, w, n in U:
        need([f for f in G if join((p,), f) in ID] == [g], "point extends different block")
        cross = []
        for _, q, _, _, _ in U:
            if q == p or join((p,), (q,)) not in ID:
                continue
            for k in range(16):
                b, f, word = route(g, w, k)
                y = named(q, k)
                for a in word:
                    need(y >> a & 1, "return not common with a possible reuse")
                    y ^= 1 << a
                need(not agrees(y, named(n, b)), "compatible with opposite partner")
                tests += 1
            cross.append(name((q,)))
        records.append(
            dict(
                block=name(g),
                source=name((p,)),
                target=name(t),
                action_types=w,
                opposite=name((n,)),
                compatible=cross,
            )
        )
    for p in ALL:
        for q in E[p].values():
            need(incompatible(p, q, 0), "action inside a face")
            ends += 1
    core = [p for p in ALL if not all(p)]
    for D in [ALL, core]:
        for f in [0, 1]:
            todo = [(0, 0)]
            seen = set(todo)
            for x in todo:
                for y in D:
                    if y in seen:
                        continue
                    if (x in E[y].values()) if f else (y in E[x].values()):
                        seen.add(y)
                        todo.append(y)
            need(seen == set(D), "core not strongly connected")
        need(all(any(incompatible(x, y, 0) for y in D if x != y) for x in D), "trivial output")
    isolated = [v for v in ALL if all(v == y or incompatible(v, y, 0) for y in ALL)]
    need(len(isolated) == 12 and set(isolated) <= set(core), "globally isolated cuts")
    return dict(cases=records, pair_tests=tests, all_actions=ends, universal=isolated, core=len(core))


def score():
    # For every fixed direction of a Y block, the actual X chart choices
    # select one of the 16 consistent colorings. No factoring of the sign matrix.
    from directed import coloring

    f, colors, cc = coloring()
    idx = {x: i for i, L in enumerate(cc) for x in L}
    total = 0
    dist = Counter()
    for phase in range(16):
        tally = Counter()
        for k in range(16):
            for g in Pre + Term:
                x = phys(g, k)
                if colors[x] ^ (phase >> idx[x] & 1):
                    tally[(g in Pre, len(g) == 2 and g in Pre)] += 1
                    total += 1
        need(
            tally == Counter({(False, False): 32, (True, False): 32, (True, True): 16}),
            "direction types",
        )
        for pre, dual in [(False, False), (True, False), (True, True)]:
            v = sum(n * (int(a) + int(pre) + int(d or dual)) for (a, d), n in tally.items())
            need(v % 16 == 0, "bad average")
            dist[pre, dual] = v // 16
    extra = 4 * dist[False, False] + 4 * dist[True, False] + 2 * dist[True, True]
    need(extra == 78 and total == 1280, "standard pair")
    return dict(off_diagonal=total, per_block=[dist[k] for k in sorted(dist)], extra=extra)


def charge():
    # Normalized to one X fork: 3 low fees and 2 high (always take
    # the high route at the two cross predecessors) and 3+1 probes.
    profiles = []
    for lp, hp in product(range(52, 67), repeat=2):
        if (lp, hp) == (52, 52):
            continue
        for l, h in product(range(2, 8), repeat=2):
            profiles.append(3 * lp + 2 * hp + 3 * l + h)
    need(min(profiles) == 270, "restricted price")
    two = dict(
        large=52 * 50,
        restricted=45 * 51 + 6 * 50,
        expanded=40 * 50 + 21 + 10 * 52 + 8 * 5,
        mixed=40 * 51 + 2 * min(profiles),
        standard=2500 + score()["extra"],
    )
    # If a lane has two minimal projections its opposite has two expensive
    # projections. Otherwise both lanes cost at least 2756.
    for joint in [False, True]:
        low = 204 if joint else 103
        e = 64 if joint else 52
        delay = min(2 * 52 + 3 * e + low, 3 * 52 + 3 * low + e, 5 * 52 + 4 * e)
        need(delay == (500 if joint else 363), "pair projection alternatives")
    tri = dict(
        global53=53 * 2500,
        large=40 * 2578 + 12 * 2500,
        three_restricted=45 * 2595 + 6 * 2500,
        pattern=40 * 2578 + 10 * 2704 + 8 * 260,
        small=40 * 2595 + 10 * 2704 + 2 * 500,
        big=19 * 2595 + 21 * (12 * 51 + 40 * 50) + 10 * 2704 + 2 * 363,
    )
    need(min(two.values()) == 2578 and min(tri.values()) == 131775, "combined bounds")
    return dict(
        pair=two,
        triple=tri,
        lower=min(tri.values()),
        upper=52 * 2578,
        excess=min(tri.values()) - 2**17,
        threshold_17=3,
    )


if __name__ == "__main__":
    print(json.dumps([check(), score(), charge()], indent=2))
