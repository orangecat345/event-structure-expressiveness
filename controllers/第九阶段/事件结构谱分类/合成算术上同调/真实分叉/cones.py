"""Actual fork constraints on the original named eight-return system.

Every proof search here computes the least equivalence relation containing
specified blocks and closed under COMMON named returns. It is a necessary
condition on a pure section; it is not a completion algorithm.
"""

import sys
from pathlib import Path
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product, combinations

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "两份两码"))
import layout
import directed
from front import C, name, need, agrees
from directed import G, Term, Pre, Active, Passive, split, phys
from cycle import ALL, vec, E, flags, START

BITS = (0, 1)
U, V = 0, 3
AIDS = tuple(i for i, g in enumerate(G) if g in Active)
TERMS = tuple(i for i, g in enumerate(G) if g in Term)
OIDS = tuple(i for i, g in enumerate(G) if g in Passive)
FORCED, COLOR, COMP = directed.coloring()
CID = {T: i for i, part in enumerate(COMP) for T in part}
ORDINARY = {phys(g, k) for g in Passive for k in range(16)}
FORKS = {x for x in range(256) if vec(x) in split}
SEVEN = tuple((-i,) for i in range(1, 8))


def phase(H, p):
    return COLOR[H] ^ (p >> CID[H] & 1)


def family(i):
    return sorted({phys(G[i], k) for k in range(16)})


def impossible(a, b):
    if a < 0 or b < 0:
        return a != b
    return not agrees(a, b)


def separate(A, B):
    return any(impossible(x, y) for x in A for y in B)


def seeds(p, s):
    return [z for z in FORCED if phase(z, p) == s]


def close(p, s, extra=()):
    """A fixed point of transitive closure and common deletions."""
    par = list(range(256))

    def root(x):
        while x != par[x]:
            x = par[x]
        return x

    def join(A):
        if not A:
            return False
        a = root(A[0])
        change = False
        for x in A[1:]:
            b = root(x)
            if b != a:
                par[b] = a
                change = True
        return change

    for h in list(seeds(p, s)) + list(extra):
        join(tuple(sorted(h)))
    while True:
        groups = defaultdict(list)
        for x in range(256):
            groups[root(x)].append(x)
        change = False
        for g in groups.values():
            if len(g) < 2:
                continue
            for j in range(8):
                bit = 1 << j
                change |= join([x ^ bit for x in g if x & bit])
        if not change:
            return tuple(sorted(tuple(h) for h in groups.values()))


def unsafe(P):
    return next(((x, y) for g in P for x, y in combinations(g, 2) if impossible(x, y)), None)


@lru_cache(None)
def denied(p, s, H):
    if any(x < 0 for x in H):
        return len(set(H)) > 1
    return bool(unsafe(close(p, s, [H])))


def ban(p, s, x, y):
    return impossible(x, y) or denied(p, s, tuple(sorted((x, y))))


def nonface(x, y, p=V):
    return all(ban(p, s, x, y) for s in BITS)


def lit(g):
    return {(0, x) if x >= 0 else (-x, 0) for x in g}


def moved(g, mask):
    return tuple(sorted(x ^ mask for x in g if x & mask == mask))


@lru_cache(None)
def endpoints(p):
    mates = defaultdict(set)
    for i in TERMS:
        for h in family(i):
            x, y = h
            if y in FORKS:
                x, y = y, x
            need(x in FORKS and y not in FORKS, "wrong terminal")
            mates[x, phase(h, p)].add(y)
    return mates


def reaches(x, y):
    """Jointly arrive at named pivots of the same count by a common deletion."""
    if x < 0 or y < 0:
        return False
    z = x & y
    while True:
        a, b = x ^ z, y ^ z
        if a in FORKS and vec(a) == vec(b):
            return True
        if z == 0:
            return False
        z = (z - 1) & (x & y)


def via_anchor(p, s, x, y):
    # Assume the code at x is assigned the Y side s when a Y fork is reached.
    if x < 0 or y < 0:
        return False
    for (z, t), mates in endpoints(p).items():
        if t != s or x & z != z:
            continue
        rest = x ^ z
        if y & rest == rest and any(impossible(y ^ rest, v) for v in mates):
            return True
    return False


def clash(p, s, x, t, y):
    if s == t:
        return ban(p, s, x, y)
    return (
        x == y
        or impossible(x, y)
        or via_anchor(p, s, x, y)
        or via_anchor(p, t, y, x)
        or nonface(x, y, p)
    )


def activation():
    need(len(FORCED) == 112 and list(map(len, COMP)) == [28] * 4, "direction closure")
    need(sorted(FORKS) == [53, 54, 57, 58, 197, 198, 201, 202], "named pivots")
    maps = {}
    for i in TERMS:
        need(all(len(endpoints(p)[x, s]) == 2 for p in (U, V) for x, s in endpoints(p)), "partner count")
        for k in range(16):
            h = phys(G[i], k)
            (x,) = set(h) & FORKS
            need(CID[h] == ((k & 3) ^ (3 if x >= 197 else 0)), "component")
            need(COLOR[h] == layout.side[i], "base orientation")
            if i in (19, 21):
                maps[x] = dict(component=CID[h], stable=phase(h, U), named=phase(h, V))
    for p in (U, V):
        data = endpoints(p)
        for x, y in product(FORKS, repeat=2):
            if vec(x) != vec(y):
                continue
            low = lambda t: next(A for (v, _), A in data.items() if v == t and vec(min(A))[0] == 0)
            high = lambda t: next(A for (v, _), A in data.items() if v == t and vec(min(A))[0] == 2)
            need(
                low(x) == low(y)
                and high(x) == high(y)
                and separate(low(x), high(y))
                and all(impossible(a, b) for a, b in product(low(x), high(y))),
                "shared mates",
            )
    for g in FORCED:
        need(
            any(t in FORCED and len(t) == 2 and set(t) & FORKS for t in directed.reach(g)), "lost route"
        )
    for k in range(16):
        g = phys(G[31], k)
        w = [h for h in directed.reach(g) if h in FORCED and set(h) & FORKS]
        need(len({vec(next(iter(set(h) & FORKS))) for h in w}) == 2, "crossing route")
        need(all(phase(g, p) == phase(h, p) for h in w for p in range(16)), "inconsistent direction")
    for r in range(1, 8):
        for x in ALL:
            if x[0] and x[1]:
                continue
            if x != (r, 0) and flags((r, 0)) == flags(x):
                need(
                    any(flags(E[r, 0][u]) != flags(E[x][u]) for u in set(E[r, 0]) & set(E[x])),
                    "registration separation",
                )
    return maps


def mask_audit():
    # A and B below are obligatory ordinary faces, not assumptions about code names.
    extras = {5: ((15, 173, 252), (175, 254)), 10: ((15, 174, 252), (175, 253))}
    successful = []
    logs = {}

    def conflict(p, s, V):
        C = close(p, s, V)
        need(any(12 in h and 83 in h for h in C) and impossible(12, 83), "no contradiction")
        return dict(label=s, given=V, classes=len(C), clash=[12, 83])

    for p in range(16):
        if p in (0, 3, 12, 15):
            successful.append(p)
            need(not any(unsafe(close(p, s)) for s in BITS), "some seed contradiction")
        elif p in extras:
            A, B = extras[p]
            need(A in ORDINARY and B in ORDINARY, "extra face must be known")
            logs[p] = [conflict(p, 1, [A]), conflict(p, 1, [B]), conflict(p, 0, [A, B])]
        else:
            logs[p] = [conflict(p, 0, [])]
    return dict(unexcluded=successful, certificates=logs)


def signed_modes():
    order = sorted(FORKS)
    d = activation()
    labels = []
    for i, j, b in product(("stable", "named"), ("stable", "named"), BITS):
        table = tuple("".join(str(d[x][i] ^ d[y][j] ^ b) for y in order) for x in order)
        need(
            all(
                (int(table[u][v]) ^ int(table[u][0]) ^ int(table[0][v]) ^ int(table[0][0])) == 0
                for u, v in product(range(8), repeat=2)
            ),
            "nonzero square",
        )
        labels.append(dict(left=i, right=j, offset=b, edges=table))
    need(len({v["edges"] for v in labels}) == 8, "sign patterns")
    return dict(pivots=d, modes=labels)


if __name__ == "__main__":
    print(signed_modes())
    print(mask_audit())
