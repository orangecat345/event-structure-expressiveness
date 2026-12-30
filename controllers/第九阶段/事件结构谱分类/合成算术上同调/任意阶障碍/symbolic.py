"""An independent symbolic congruence closure. Store minimal selections proving
each equality, and propagate across physical edges. No order cutoff."""

from prime_task import need
from itertools import combinations, product
from collections import deque, defaultdict, Counter


def includes(F, x):
    if len(F) <= 1 << min(x.bit_count(), 8):
        return any((m & x) == m for m in F)
    if x.bit_count() > 12:
        return any((m & x) == m for m in F)
    y = x
    while y:
        if y in F:
            return True
        y = (y - 1) & x
    return False


def insert(F, x):
    if includes(F, x):
        return False
    F.difference_update([m for m in F if (x & m) == x])
    F.add(x)
    return True


def propagate(G):
    P = G.blocks()
    digits = {i: 1 << j for j, i in enumerate(sorted(P))}
    back = {v: k for k, v in digits.items()}
    # Tag and zero-marker blocks constitute a closed partition with no
    # outgoing step to the main part. Always allowable together.
    main = set(G.main)
    for i, g in P.items():
        if g & main:
            need(g <= main, "mixed probe")
        else:
            D = {}
            for x in g:
                need(len(G.owners[x]) == 1, "tag overlap")
                for a, (_, y) in G.steps[x].items():
                    need(y not in main and D.setdefault(a, G.owners[y]) == G.owners[y], "nonfree probe")
    owners = {x: set(G.owners[x]) for x in main}
    # Pairwise intersection on actual membership sets implies joint
    # intersection: the doubletons are the edges of a matching.
    mate = {}
    for U in owners.values():
        need(1 <= len(U) <= 2, "width")
        if len(U) == 2:
            for a, b in [tuple(U), tuple(reversed(tuple(U)))]:
                need(mate.setdefault(a, b) == b, "unproven Helly property")
    M = {x: {a: y for a, (_, y) in G.steps[x].items() if y in main} for x in main}
    E = {x: {} for x in main}
    Bits = {x: sum(digits[i] for i in U) for x, U in owners.items()}
    # Distinct full blocks meeting at a point cannot be two whole classes.
    # Principal equalities are already transitively closed within each block.
    need(all(P[i] - P[j] and P[j] - P[i] for i, j in mate.items()), "required antichain")
    pending = deque()
    bad = {digits[i] | digits[j] for i, j in mate.items()}

    def add(x, y, m):
        if x == y or includes(bad, m):
            return
        if not owners[x] & owners[y]:
            insert(bad, m)
            return
        if y not in E[x]:
            E[x][y] = E[y][x] = set()
        if insert(E[x][y], m):
            pending.append((x, y, m))

    for i, g in P.items():
        if g & main:
            for x, y in combinations(sorted(g), 2):
                add(x, y, digits[i])
    while pending:
        x, y, m = pending.popleft()
        if m not in E[x][y] or includes(bad, m):
            continue
        for a, v in M[x].items():
            if a in M[y]:
                add(v, M[y][a], m)
        # If a direct equality is combined with a non-direct one, the latter
        # will see the former. Every direct equality was entered before the loop.
        if m & Bits[x] & Bits[y]:
            continue
        for u, v in ((x, y), (y, x)):
            for w, F in list(E[u].items()):
                if w != v:
                    for t in tuple(F):
                        add(w, v, t | m)

    def mask(x):
        while x:
            y = x & -x
            yield back[y]
            x ^= y

    return {frozenset(mask(m)) for m in bad}


def triggers(G):
    # Build predicted formula independently of symbolic transitivity.
    def firing(h, l, a):
        # Every nonempty proper prefix of this word, plus the source.
        Y = {h}
        p = l
        for b in G.words[a][:-1]:
            p = G.steps[p][b][1]
            (i,) = G.owners[p]
            need(G.anchor[i] == h, "wrong prefix source")
            Y.add(i)
        need(len(Y) == len(G.words[a]), "repeated trigger")
        return Y

    for t, e in enumerate(G.edges):
        i, L, R, X, u, p, q, a, b, c, w = G.port[t]
        T = firing("H" + str(i), p, u[1])
        D = firing("D" + str(t), X[0], w)
        yield [T, D | {"B" + str(i)}]
        if t not in G.disabled:
            yield [T] + [firing("H" + str(e[j]), L[j], u[j]) for j in range(1, len(e))]


def formula(G):
    Q = {frozenset(g) for pools in triggers(G) for g in product(*pools)}
    known = set()
    for g in sorted(Q, key=len):
        if not any(frozenset(h) in known for i in range(2, len(g)) for h in combinations(g, i)):
            known.add(g)
    return known


def symbolic(G):
    F = propagate(G)
    A = formula(G)
    need(
        F == A,
        ("symbolic disagreement", len(F), len(A), next(iter(F - A), None), next(iter(A - F), None)),
    )
    return F
