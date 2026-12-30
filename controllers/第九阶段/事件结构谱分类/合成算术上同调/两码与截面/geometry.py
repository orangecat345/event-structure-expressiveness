"""Exhaustive finite geometry on one 81-row chart, with physical-mask checks."""

from directed import *
from cycle import ALL, incompatible, flags, strong, report, E
from certificate import charts, P, rotate


def packing():
    low = {x for x in V if not any(b == x for a, b in pairs)}
    high = {x for x in V if not any(a == x for a, b in pairs)}
    iso = {x for x in V if len(row[x]) == 1}
    mid = {x for x in V if x[0] == 1} | iso
    H = [low, mid, high]
    need(len(iso) == 14 and set.union(*H) == set(V) and all(len(L) == 41 for L in H), "pack sizes")
    for L in H:
        need(all(not set(g) & L or len(set(g) & L) == 1 for g in C), "packing meets a clique twice")
    marks = {g: {i for i, L in enumerate(H) if L.intersection(g)} for g in C}
    need(all(len(marks[g]) >= min(2, len(g)) for g in C), "one marker nonsingleton")
    # Enumerate all incomparable co-compatible pairs, independently of FIT order.
    fits = 0
    for a in TRIPLES + EDGES:
        for g, h in combinations([e for i in range(1, len(a)) for e in combinations(a, i)], 2):
            if join(g, h) != a or set(g) <= set(h) or set(h) <= set(g):
                continue
            fits += 1
            need(3 not in (len(marks[g]), len(marks[h])), "three marks nonisolated")
            if len(marks[g]) == len(marks[h]) == 2:
                need(set(g) & set(h), "two marks without repeated row")
            if len(marks[g]) == 1:
                need(not marks[g] & marks[h], "singleton collision")
            if len(marks[h]) == 1:
                need(not marks[g] & marks[h], "singleton collision")
    # The seven special rows and every base row are covered on the 16 charts.
    # Check the common-suffix incompatibility using the actual action graph.
    domain = [(0, i) for i in range(256)] + [(i, 0) for i in range(1, 8)]
    special = domain[-7:]
    need(all(incompatible(x, y, 0) for x in special for y in domain if x != y), "registration collision")
    return dict(
        distinct_groups=[len(L) + 7 for L in H],
        special=len(iso) + 7,
        markers=dict(Counter(len(s) for s in marks.values())),
        neighbors=fits,
    )


def compatibility():
    # Direct greatest fixed point of the legal-common-suffix rule on ALL cuts.
    seen = {(x, y) for x, y in combinations(ALL, 2) if flags(x) == flags(y)}
    sizes = []
    while True:
        sizes.append(len(seen))
        rest = {
            (x, y)
            for x, y in seen
            if all(
                E[x][a] == E[y][a] or tuple(sorted((E[x][a], E[y][a]))) in seen
                for a in E[x].keys() & E[y].keys()
            )
        }
        if seen == rest:
            break
        seen = rest
    need(
        seen == {(x, y) for x, y in combinations(ALL, 2) if not incompatible(x, y, 0)},
        "wrong suffix test",
    )
    return dict(sizes=sizes, graph=strong(), charts=charts())


def cases():
    need({tuple(sorted(rotate(c, p) for c in G)) for p in P} == set(allG), "different orbits")
    need(Counter(x for g in G for x in g) == Counter(V) + Counter(split), "wrong multiplicity")
    need(all(join(g, h) not in ID for g, h in combinations(G, 2)), "two compatible supports")
    need(
        sum(len(g) == 1 for g in G) == 14 and all(not neigh[g] for g in Passive + Pre),
        "ordinary or predecessor not maximal",
    )
    ext = {name(t): sorted(name(tuple(set(h) - set(t))) for h in neigh[t]) for t in Term}
    need(
        ext
        == {
            "0210/1102": ["2000", "2001"],
            "1102/2021": ["0212", "0222"],
            "0201/1120": ["2000", "2010"],
            "1120/2012": ["0221", "0222"],
        },
        "extra terminal row",
    )
    escape = {"0212/2021": (3, "0211/2020"), "0221/2012": (2, "0211/2002")}
    collisions = {}
    tests = 0
    for u in Potential:
        collide = [t for t in Term if join(u, t) in ID]
        need(len(collide) <= 1, "two terminal collisions")
        if not collide:
            continue
        (t,) = collide
        need(len(u) == 2 and len(set(u) & set(t)) == 1, "bad collision")
        (extra,) = set(u) - set(t)
        (g,) = [f for f in G if extra in f]
        info = dict(terminal=name(t), point=name((extra,)), other=name(g))
        if g in Passive:
            (y,) = set(u) - {extra}
            need(any(not agrees(named(z, 0), named(y, 0)) for z in g if z != extra), "no ordinary fork")
        else:
            need(g in Pre and name(u) in escape, "other type of collision")
            i, dest = escape[name(u)]
            h = delete(u, i)
            need(
                name(h) == dest
                and h in Potential
                and len(activation(h)) == 2
                and activation(h) <= set(Passive)
                and all(join(h, f) not in ID for f in Term),
                "image does not force an isolated extra face",
            )
            info.update(delete=i, image=dest)
            for k in range(16):
                l, p, w = route(u, (i,), k)
                need(p == phys(h, l), "escape word on actual names")
                tests += 1
        collisions[name(u)] = info
    need(len(collisions) == 8 and tests == 32, "wrong expansion cases")
    return dict(
        ordinary=len(Passive) + 7,
        predecessors=len(Pre),
        endpoints=ext,
        extra_options=len(Potential),
        collisions=collisions,
        escape_paths=tests,
    )


def check():
    return dict(graph=compatibility(), packing=packing(), extension=cases())


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
