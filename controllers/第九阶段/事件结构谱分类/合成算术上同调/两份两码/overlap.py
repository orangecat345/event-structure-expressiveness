"""Two deterministic partitions on the five-star of named charts."""

from pathlib import Path
import sys

LOC = Path(__file__).resolve().parent
sys.path.insert(1, str(LOC.parent / "两码与截面"))
from front import *


def overlay(keys=STAR, a=2, m=44):
    s = SAT()
    add = s.add
    var = s.var

    def ident(k, c):
        return tuple(sorted(named(x, k) for x in c))

    def edge(j, k, c):
        return var(("bond", j, ident(k, c)))

    for k in keys:

        def label(j, c):
            return var(("on", j, k, c))

        for j in [0, 1]:
            for x in V:
                L = [label(j, c) for c in row[x]]
                add(*L)
                s.atmost(L, 1)
            for c in EDGES + TRIPLES:
                v = edge(j, k, c)
                add(-v, *(label(j, h) for h in HIT[c]))
                for h in HIT[c]:
                    add(-label(j, h), v)
                if len(c) == 2:
                    for i in range(4):
                        if c[0][i] and c[1][i]:
                            b = k if c[0][i] == c[1][i] else k ^ (1 << i)
                            add(-v, edge(j, b, delete(c, i)))
            for end in [0, -1]:
                L = []
                for x in V:
                    if not any(c[end] != x for c in row[x]):
                        continue
                    v = var()
                    for c in row[x]:
                        if c[end] == x:
                            add(-label(j, c), v)
                    L.append(v)
                s.atmost(L, 4)
        U = defaultdict(list)
        for c in C:
            common = var()
            add(-label(0, c), -label(1, c), common)
            add(-common, label(0, c))
            add(-common, label(1, c))
            U[c].append(common)
        for j in [0, 1]:
            lone = []
            for c in EDGES + TRIPLES:
                v = var(("only", j, k, c))
                add(-v, label(j, c))
                add(-v, -edge(1 - j, k, c))
                add(-label(j, c), edge(1 - j, k, c), v)
                lone.append(v)
                U[c].append(v)
            if a:
                s.atmost(lone, a)
        for end in [0, -1]:
            v = []
            for x in V:
                L = [w for c in row[x] if c[end] == x for w in U[c]]
                t = s.count(L, 2)
                if not any(c[end] != x for c in row[x]):
                    t = t[1:]
                v.extend(t)
            s.atmost(v, m - 41)
    return s


def mark(s, keys=STAR, anchor=0):
    U = sorted({named(x, k) for x in V for k in keys})

    def bond(j, x, y):
        return s.ids.get(("bond", j, tuple(sorted((x, y)))))

    def tag(j, x, k):
        return s.var(("clr", j, x, k))

    for j in [0, 1]:
        for x in U:
            s.add(-tag(j, x, 0), -tag(j, x, 1))
        for x, y in combinations(U, 2):
            e = bond(j, x, y)
            if e:
                s.add(-e, bond(1 - j, x, y), tag(j, x, 0), tag(j, x, 1))
                for i in range(2):
                    u, v = tag(j, x, i), tag(j, y, i)
                    s.add(-e, -u, v)
                    s.add(-e, -v, u)
                    s.add(-u, -v, e)
            elif not agrees(x, y):
                for i in range(2):
                    s.add(-tag(j, x, i), -tag(j, y, i))
    if anchor is not None:

        def label(c):
            return s.ids["on", 0, anchor, c]

        l = []
        for x in V:
            if any(c[0] != x for c in row[x]):
                v = s.var(("witness", x))
                l.append(v)
                s.add(-v, *(label(c) for c in row[x] if c[0] == x))
        s.atmost([-v for v in l], len(l) - 4)
    return s


def anchor(s, keys=STAR, j=0, k=0, colored=True):
    A = {named(x, k) for x in V}
    B = {named(x, h) for x in V for h in keys}
    U = B

    def tag(x, t):
        return s.var(("clr", j, x, t))

    def e(x, y):
        return s.var(("bond", j, tuple(sorted((x, y)))))

    def nearby(x, y):
        return agrees(x, y)

    for x in sorted(U - A):
        L = [y for y in sorted(A) if nearby(x, y)]
        s.add(*(e(x, y) for y in L))
        for y in L:
            v = e(x, y)
            for i in range(8):
                b = 1 << i
                if (x & y) & b:
                    s.add(-v, e(x ^ b, y ^ b))
            if colored:
                for i in [0, 1]:
                    s.add(-v, -tag(x, i), tag(y, i))
                    s.add(-v, -tag(y, i), tag(x, i))
        for y, z in combinations(L, 2):
            v, w = e(x, y), e(x, z)
            if not nearby(y, z):
                s.add(-v, -w)
            else:
                t = e(y, z)
                s.add(-v, -w, t)
                s.add(-t, -v, w)
                s.add(-t, -w, v)
    for x, y in combinations(sorted(U - A), 2):
        if not nearby(x, y) or ("bond", j, (x, y)) not in s.ids:
            continue
        t = e(x, y)
        for z in sorted(A):
            if not nearby(x, z):
                if nearby(y, z):
                    s.add(-t, -e(y, z))
            elif not nearby(y, z):
                s.add(-t, -e(x, z))
            else:
                v, w = e(x, z), e(y, z)
                s.add(-t, -v, w)
                s.add(-t, -w, v)
                s.add(-v, -w, t)
    return s


def formula(narrow=False, cap=44):
    if narrow:
        return anchor(mark(overlay(m=cap)))
    return anchor(overlay(a=0, m=cap), colored=False)


def control(narrow=False):
    # With one more facet allowed, put exactly the same optimum 45-table
    # in both slots. Every auxiliary variable is then set by a true prefix count.
    from order import blocks
    from cycle import vec

    good = set(blocks(45))
    val = {x: i for i, g in enumerate(blocks(45)) for x in g}
    fw = formula(narrow, 45)
    true = set()
    aux = set()
    for z, t in fw.ids.items():
        if isinstance(z, int):
            aux.add(t)
            continue
        if z[0] == "on":
            ok = z[-1] in good
        elif z[0] == "bond":
            ok = len({val[vec(x)] for x in z[-1]}) == 1
        elif z[0] == "witness":
            ok = any(g[0] == z[1] for g in good)
        else:
            need(z[0] in ("only", "clr"), "unknown key")
            ok = False
        if ok:
            true.add(t)
    rounds = 0
    while True:
        rounds += 1
        old = len(true)
        for c in fw.F:
            if any(x in true or (x < 0 and -x not in true) for x in c):
                continue
            unassigned = [t for t in c if t in aux]
            need(len(unassigned) == 1, "failed positive control")
            true.update(unassigned)
        if old == len(true):
            break
    need(all(any((t > 0) == (abs(t) in true) for t in c) for c in fw.F), "bad positive witness")
    return dict(cap=45, rounds=rounds, variables=len(fw.ids), clauses=len(fw.F), positive=len(true))
