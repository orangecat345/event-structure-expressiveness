"""All 1024 three-uniform hypergraphs on five named vertices.
For each input activate exactly the prescribed triples by switching two arcs."""

from itertools import combinations, product
from collections import Counter
from grid import make, complete, need
from proofcheck import rigidity
from compare import shell, fingerprint
from symbolic import symbolic


def exhaustive():
    n, E = complete(3)
    D = 1 << len(E)
    q = make(n, E, switch=set(), universal=True)
    q.controller()
    M = shell(q)
    visible = Counter()
    unsat = Counter()
    codes = []
    L0 = None
    for m in range(D):
        if m % 256 == 0:
            print("UNIVERSAL SETTINGS", m, "of", D, flush=True)
        G = make(n, E, switch={j for j in range(len(E)) if m >> j & 1}, universal=True)
        G.validate()
        G.controller()
        rigidity(G)
        need(q.rows == G.rows and shell(G) == M, "changed controller")
        diff = sum(G.steps[x][a][1] != y for x in q.steps for a, (_, y) in q.steps[x].items())
        need(diff == 2 * m.bit_count(), "not independent")
        F = symbolic(G)
        pri = {f for f in F if len(f) == 3}
        L = {e for e in F if len(e) == 2}
        if m == 0:
            L0 = L
        need(L == L0 and len(pri) + len(L) == len(F), "changed low skeleton")
        bits = sum(1 << i for i, e in enumerate(E) if frozenset(f"H{j}" for j in e) in pri)
        need(len(pri) == bits.bit_count() and bits == D - 1 - m, "inconsistent selection")
        codes.append(bits)
        if not any(
            all(len({bool(c >> int(i[1:]) & 1) for i in U}) == 2 for U in pri)
            for c in range(1 << (n - 1))
        ):
            unsat[len(pri)] += 1
        visible[len(pri)] += 1
    need(len(set(codes)) == D and unsat == {10: 1}, "census")
    return dict(
        masks=D,
        counts=sorted(visible.items()),
        no_two=sorted(unsat.items()),
        encoded_sha256=fingerprint(codes),
        common=M,
    )


def triples(x, y, p, q, r):
    skip = frozenset((x, p, q))
    return [u for u in combinations((x, p, q, y, r), 3) if frozenset(u) != skip]


def verify_gadgets():
    # x and y must have opposite colours. Clauses are checked exhaustively
    # for both choices of the reference colour and each auxiliary bit.
    tests = Counter()
    for c in product((0, 1), repeat=5):
        ok = all(len({c[i] for i in e}) == 2 for e in triples(0, 1, 2, 3, 4))
        need(ok == (c[0] == c[2] == c[3] != c[1] == c[4]), "opposition")
        if ok:
            tests["opposite"] += 1
    for x, y, z, b in product((0, 1), repeat=4):
        legal = [a for a in [0, 1] if len({x, y, a}) > 1 and len({1 - a, z, b}) > 1]
        need(bool(legal) == (x != b or y != b or z != b), "NAE expansion")
        tests["NAE"] += 1
    return dict(tests)
