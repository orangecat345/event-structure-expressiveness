"""Local optimal support classification from the integer cut certificate.
This comparison uses neither the SAT solver nor its frozen LRAT proof.
"""

from front import patterns, combinations
from collections import Counter, defaultdict
import json
from certificate import V, C, P, audit, perm, rotate, name, parse, need, delete, dec, named, agrees

bill, ties, regular, weights, fixed = audit()
regular = set(regular)
FULL = (1 << len(ties)) - 1
row = {x: sum(1 << i for i, c in enumerate(ties) if x in c) for x in V}


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def allcontain(a):
    out = FULL
    for x in a:
        out &= row[x]
    return out


def imply(c):
    out = []
    for j in range(4):
        v = tuple(dec(x, j) for x in c if x[j] == 2)
        # A return of the non-designated identity stays in the same chart.
        if len(v) > 1:
            out.append(allcontain(v))
        # The designated identity also stays if all positive counts are 1.
        if not any(x[j] == 2 for x in c):
            w = delete(c, j)
            if len(w) > 1:
                out.append(allcontain(w))
    return out


def change(g, i):
    return [allcontain(remove) for j in bits(g) if len(remove := delete(ties[j], i)) > 1]


def signature(g, i):
    faces = {tuple(x for x in ties[j] if x[i] != 1) for j in bits(g)}
    return tuple(sorted(e for e in faces if not any(set(e) < set(f) for f in faces)))


def solve():
    """Branch on exact-cover rows only. Filter other necessary constraints at leaves."""
    conflicts = []
    for c in ties:
        m = 0
        for x in c:
            if x in regular:
                m |= row[x]
        conflicts.append(m)
    requires = list(map(imply, ties))
    remaining = [row[x] for x in sorted(regular)]
    stats = Counter()

    def visit(chosen, free, todo):
        stats["nodes"] += 1
        if chosen.bit_count() > 43:
            return
        if not todo:
            if chosen.bit_count() != 43 or any(not t & chosen for t in row.values()):
                return
            stats["raw"] += 1
            if all(m & chosen for i in bits(chosen) for m in requires[i]):
                yield chosen
            return
        candidates = min((t & free for t in todo), key=int.bit_count)
        for i in bits(candidates):
            b = 1 << i
            yield from visit(chosen | b, free & ~conflicts[i], [t for t in todo if not t & b])

    options = list(visit(0, FULL, remaining))
    stats["same_chart"] = len(options)
    valid = set(options)
    for i in range(4):
        groups = defaultdict(list)
        req = {g: change(g, i) for g in options}
        for g in options:
            groups[signature(g, i)].append(g)
        ok = {
            g
            for bucket in groups.values()
            for g in bucket
            if any(all(a & h for a in req[g]) and all(b & g for b in req[h]) for h in bucket)
        }
        stats["neighbor_" + str(i)] = len(ok)
        valid &= ok
    stats["final"] = len(valid)
    return stats, sorted(tuple(sorted(ties[i] for i in bits(m))) for m in valid)


def check():
    stats, modes = solve()
    need((stats["raw"], stats["same_chart"], stats["final"]) == (103275, 405, 3), "support alternatives")
    need(modes == patterns(), "computed contact families differ from the exhibited supports")
    size = []
    for i in range(4):
        seen = set()
        for fam in modes:
            g = sum(1 << ties.index(c) for c in fam)
            face = signature(g, i)
            need(face not in seen and () not in face, "ambiguous restriction")
            seen.add(face)
            # Check the actual restriction after removing strict subfaces.
            cover = {
                t
                for c in fam
                for j in range(1, len(c) + 1)
                for t in combinations(c, j)
                if all(x[i] != 1 for x in t)
            }
            need(
                cover == {t for c in face for j in range(1, len(c) + 1) for t in combinations(c, j)},
                "lost subface",
            )
            for d in change(g, i):
                need(d & g, "support not closed under a common return")
        size.append(sorted(map(len, seen)))
    return dict(alternatives=stats, face_sizes=size, cover=[list(map(name, g)) for g in modes])


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
