"""Independent set-based lifting. Start with no compatibility allowances
apart from the physical test, apply named derivatives as obligations, and
retry to a fixed point. No bit-vector incidence data from labelled.py."""

from collections import Counter
from itertools import combinations, product
import centre
from centre import need, records
from cycle import flags
from pathlib import Path

world = set(range(256))
letters = [1 << j for j in range(8)]


def image(A, m):
    return {x ^ m for x in A if x & m == m}


def root(row):
    return sum((0, 1, 3)[d] * 4**i for i, d in enumerate(row))


frame = {root(t) for t in product(range(3), repeat=4)}


def count_mask(x):
    return tuple(((x >> (2 * i)) & 3).bit_count() for i in range(4))


# Check the physical predicate directly by the greatest common suffix test:
# if either primitive flags or augmented empty bit disagree, mark that pair.
def compatibility():
    low = {}
    for x in range(256):
        for y in range(256):
            low[x, y] = (flags((0, x)), x == 0) == (flags((0, y)), y == 0) and all(
                low[x ^ m, y ^ m] for m in letters if x & y & m
            )
    need(all(centre.agrees(*k) == v for k, v in low.items()), "physical criterion")
    return [{y for y in world if low[x, y]} for x in range(256)]


OK = compatibility()


def clauses():
    """Check the starting obligations and all blocked charts, without
    assuming that rotated labels have the same off-chart completions."""
    known = set()
    expanded = Counter()
    GROUPS = set(centre.C)
    need(len(frame) == 81 and len(centre.C) == 1015, "base census")
    for h in records():
        need(centre.cat.canon(h) == h and len(h) in [43, 44], "representative")
        for g in centre.cat.orbit(h):
            need(g not in known and len(g) == len(set(g)) and set(g) <= GROUPS, "unique")
            known.add(g)
            expanded[len(g)] += 1
        B = [{root(x) for x in b} for b in h]
        need(all(not (a <= b or b <= a) for a, b in combinations(B, 2)), "antichain")
        need(all(1 <= sum(x in b for b in B) <= 2 for x in frame), "centre incidence")
        need(all(len(b) == len({(x & 3).bit_count() for x in b}) for b in B), "end uniqueness")
        T = [set.intersection(*(OK[x] for x in b)) - (frame - b) for b in B]
        need(set.union(*T) == world, "uncovered")
        for b, a in zip(h, T):
            need(a == centre.EXT[b], "extension lists")
            Z = set()
            A = {root(x) for x in b}
            for d in range(1, 256):
                R = image(A, d)
                if len(R) < 2:
                    continue
                Z.add(frozenset(R))
                need(any(R <= a for a in T), "missing image")
            need(Z == {frozenset(u) for u in centre.targets(centre.OCC[b])}, "omitted or spurious word")
    need(len(records()) == 636 and expanded == {43: 12, 44: 3540}, "wrong orbits")
    return dict(orbits=len(records()), expanded=expanded)


def shadow(h):
    n = len(h)
    L = [{root(x) for x in row} for row in h]
    U = [(world - frame) | a for a in L]
    while True:
        changed = False
        for i in range(n):
            a = L[i]
            b = U[i].intersection(*(OK[x] for x in a))
            if not a <= b:
                return
            if b != U[i]:
                U[i] = b
                changed = True
        lo = [set() for _ in range(256)]
        hi = [set() for _ in range(256)]
        for k in range(n):
            for x in L[k]:
                lo[x].add(k)
            for x in U[k]:
                hi[x].add(k)
        add = [set() for _ in range(n)]
        drop = [set() for _ in range(n)]
        for x in world:
            if len(lo[x]) > 2 or len(hi[x]) == 0:
                return
            if len(lo[x]) == 2:
                for i in hi[x] - lo[x]:
                    drop[i].add(x)
            if len(hi[x]) == 1:
                add[next(iter(hi[x]))].add(x)
        for k in range(n):
            for m in letters:
                src = image(L[k], m)
                if not src:
                    continue
                target = set.intersection(*(hi[x] for x in src))
                if not target:
                    return
                if len(target) == 1:
                    add[next(iter(target))].update(src)
                for x in U[k] - L[k]:
                    if x & m and target.isdisjoint(hi[x - m]):
                        drop[k].add(x)
        for i in range(n):
            if add[i] - L[i] or drop[i] & U[i]:
                changed = True
                L[i].update(add[i])
                U[i].difference_update(drop[i])
            if L[i] - U[i]:
                return
        if not changed:
            return L, U


def valid(B):
    if any(not b <= OK[x] for b in B for x in b):
        return False
    if any(sum(x in b for b in B) not in (1, 2) for x in world):
        return False
    for f in B:
        for k in letters:
            g = image(f, k)
            if g and not any(g <= p for p in B):
                return False
    return True


def replay():
    import labelled

    kept = []
    restrictions = []
    for j, h in enumerate(records()):
        if len(h) != 44:
            continue
        data = shadow(h)
        old = labelled.propagate(h)
        if data is None:
            need(isinstance(old, str), "bit propagation accepts more")
            continue
        need(not isinstance(old, str), "set propagation accepts more")
        L, U = data
        need(
            [set(f) for f in old[0]] == L and [set(labelled.bits(b)) for b in old[1]] == U,
            "different envelope",
        )
        kept.append(j)
        if j not in labelled.BIDS:
            continue
        sol = set()
        choices = [(p, x) for p in range(44) for x in sorted(U[p] - L[p])]
        for vals in product([False, True], repeat=len(choices)):
            F = [s.copy() for s in L]
            for b, (p, x) in zip(vals, choices):
                if b:
                    F[p].add(x)
            if valid(F):
                sol.add(tuple(map(frozenset, F)))
        expected = {tuple(map(frozenset, A)) for _, A in labelled.cases(j)}
        need(sol == expected, "different variants")
        restrictions.append((j, len(sol)))
    need(len(kept) == 56 and sum(n for _, n in restrictions) == 85, "census")
    return dict(kept=kept, variants=restrictions, physical=256**2)


if __name__ == "__main__":
    print(clauses(), replay())
