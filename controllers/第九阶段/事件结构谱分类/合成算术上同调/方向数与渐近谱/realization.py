"""Realize two different order complexes with exactly one labelled controller.
The selected supports come from a finite prime event structure.
Only the terminal edges of straight arms are exchanged."""

from pathlib import Path
import sys
from itertools import combinations, product
from collections import Counter
import json, hashlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "任意阶障碍"))
from grid import make, need
from proofcheck import rigidity, Congruence
from symbolic import symbolic
from compare import shell, fingerprint


def replace(G, enable):
    # All triples were disabled before this call. Each has its own stub.
    for t in enable:
        i, _, R, X, u, *_ = G.port[t]
        r, p, a = R[-1], f"v{i}", u[-1]
        j, y = G.steps[r][a]
        l, z = G.steps[p][a]
        need(y == "stub" + str(t) and z == X[-1] and len(G.words[a]) == 1, "not a dormant link")
        G.steps[r][a] = (j, z)
        G.steps[p][a] = (l, y)
        G.disabled.remove(t)
    # Use the very same event identifiers. Derive configurations and causes
    # again after rerouting the terminal arcs. No event in these straight arms
    # was concurrent with another one.
    start = "root"
    seen = {start: frozenset()}
    q = [start]
    while q:
        x = q.pop()
        z = seen[x]
        for a, (e, y) in G.steps[x].items():
            need(e not in z and len(G.config[y]) == len(z) + 1, "rank changed")
            if e not in G.co:
                G.past[e] = z
            if y in seen:
                need(seen[y] == z | {e}, "noncommuting square")
            else:
                seen[y] = z | {e}
                q.append(y)
    need(seen.keys() == G.config.keys(), "lost target")
    G.config = seen


def pair_data(n, t, m):
    # K=(U_n,2)^t versus the lift of U_m,2 along a balanced surjection.
    V = list(product(range(n), repeat=t))
    v = len(V)
    need(3 <= m <= v, "target size")
    E = list(combinations(range(v), 3))
    X = set()
    Y = set()
    for j, e in enumerate(E):
        if any(len({V[i][k] for i in e}) == 3 for k in range(t)):
            X.add(j)
        if len({i % m for i in e}) == 3:
            Y.add(j)
    return V, E, X, Y


def generate(n, t, m, side, route=False):
    V, E, X, Y = pair_data(n, t, m)
    j = len(V)
    # Append a universal conflicting letter. It is never a pivot.
    G = make(j + 1, E + [(i, j) for i in range(j)], switch=set(range(len(E))), spine=route)
    replace(G, [X, Y][side])
    return G


def read(n, t, m, side, route):
    V, E, X, Y = pair_data(n, t, m)
    v = len(V)
    G = generate(n, t, m, side, route)
    tables = {**G.validate(), **G.controller(), **rigidity(G)}
    C = shell(G)
    # All forbidden selections come from common-word equality propagation,
    # then compare them with the predicted quotient. Check forward images
    # and backward preimages of minimal obstructions under both maps.
    U = symbolic(G)

    def f(k):
        if k.startswith("H"):
            i = int(k[1:])
            if i < v:
                return i if not side else i % m
        return v

    tag = range(v if not side else m)
    W = {frozenset((i, v)) for i in tag}
    if not side:
        W.update(frozenset(E[j]) for j in X)
    else:
        W.update(map(frozenset, combinations(range(m), 3)))
    need(all(frozenset(map(f, g)) in W for g in U), "not a quotient")
    need(all(frozenset(f"H{i}" for i in g) in U for g in W), "section")

    # A concrete coloring of the entire controller. Check by merging actual
    # points in the original full graph, including all tag tests.
    def key(k):
        i = f(k)
        if i == v:
            return -1
        if side:
            return i // 2
        if n == 3 and t == 2:
            return next(c for c in range(3) if c not in V[i])
        need(n % 2 == 0, "grouping")
        return tuple(a // 2 for a in V[i])

    T = Congruence(G)
    palette = {key(k) for k in T.B}
    need(all(T.test([l for l in T.B if key(l) == c]) for c in palette), "invalid face")
    return dict(
        shell=C,
        **tables,
        blocks_covered_by=len(palette),
        forbidden=sorted(Counter(map(len, U)).items()),
        quotient=sorted(Counter(map(len, W)).items()),
        forbidden_digest=fingerprint(sorted(sorted(z) for z in U)),
    )


def full_pair(n, t, m, route=False):
    V, E, X, Y = pair_data(n, t, m)
    A, B = [read(n, t, m, s, route) for s in range(2)]
    need(A["shell"] == B["shell"], "record mismatch")
    need(
        all(A[k] == B[k] for k in ("codes", "steps", "rows", "incidences", "points", "events", "tags")),
        "different physical dimensions",
    )
    need(A["blocks_covered_by"] == B["blocks_covered_by"], "different integer price")
    return dict(
        n=n,
        t=t,
        m=m,
        switches=len(E),
        toggled=len(X ^ Y),
        changed_slots=2 * len(X ^ Y),
        route=route,
        first=A,
        second=B,
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    a = ArgumentParser(description=__doc__)
    a.add_argument("--larger", action="store_true")
    opt = a.parse_args()
    print(json.dumps(full_pair(4, 2, 8) if opt.larger else full_pair(3, 2, 5, True), sort_keys=True))
