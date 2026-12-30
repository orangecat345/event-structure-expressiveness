"""Matched event structures. --table emits all events, relations, configurations
and both deterministic control tables, without listing the histories."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import comb
from hashlib import sha256
import json
from grid import make, complete, need
from proofcheck import rigidity, verify_faces, Congruence
from symbolic import symbolic


def fingerprint(k):
    return sha256(
        json.dumps(k, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode()
    ).hexdigest()


def matrix_rank(columns):
    basis = {}
    for u in columns:
        while u:
            i = u.bit_length() - 1
            if i not in basis:
                basis[i] = u
                break
            u ^= basis[i]
    return len(basis)


def highest(S, faces):
    # Reduced chains. For |S|=2 the ridge is empty; its boundary condition is
    # augmentation, since each vertex maps to the empty face.
    m = len(S)
    ridges = {w: i for i, w in enumerate(combinations(S, m - 2))}
    F = [v for v in combinations(S, m - 1) if faces[v]]
    cols = [sum(1 << ridges[w] for w in combinations(v, m - 2)) for v in F]
    return len(F) - matrix_rank(cols) - int(faces[S])


def induced(G):
    test = Congruence(G, True).test
    H = [f"H{i}" for i in range(G.n)]
    faces = {}
    positive = []
    for r in range(len(H) + 1):
        for w in combinations(H, r):
            faces[w] = test(w)
            if r < 2:
                continue
            b = highest(w, faces)
            need(b in (0, 1), "wrong dimension")
            if b:
                positive.append(frozenset(w))
    return set(positive)


def binary_check(G):
    # Independently materialize conflict as a bit matrix. Check its heredity.
    n = len(G.past)
    allbits = (1 << n) - 1
    pred = [sum(1 << v for v in P) for P in G.past]
    desc = [0] * n
    for i, P in enumerate(G.past):
        for d in P:
            desc[d] |= 1 << i
    conflict = [
        allbits ^ (pred[i] | desc[i] | (1 << i) | sum(1 << a for a in G.co.get(i, ()))) for i in range(n)
    ]
    for i, P in enumerate(G.past):
        for d in P:
            need((conflict[d] & ~conflict[i]) == 0, "nonhereditary conflict")
    graph = {sum(1 << a for a in c): s for s, c in G.config.items()}
    reach = {0}
    q = [(0, 0)]
    while q:
        c, ban = q.pop()
        rest = allbits & ~(c | ban)
        legal = {}
        while rest:
            b = rest & -rest
            rest -= b
            e = b.bit_length() - 1
            if pred[e] & ~c:
                continue
            y = b | c
            need(G.names[e] not in legal, "duplicate label")
            legal[G.names[e]] = e, graph[y]
            if y not in reach:
                reach.add(y)
                q.append((y, ban | conflict[e]))
        need(legal == G.steps[graph[c]], "enabling mismatch")
    need(len(reach) == len(graph), "conflict connectivity")
    return sum(m.bit_count() for m in conflict) // 2


def coloring(G, r):
    good = bool(G.disabled)

    def color(j):
        k = G.anchor.get(j, j)

        def point(i):
            return int(i >= r) if good else i // (r - 1)

        if k[0] == "H":
            return point(int(k[1:]))
        if k[0] == "B":
            return int(not point(int(k[1:])))
        if k[0] == "D":
            return int(not point(G.edges[int(k[1:])][0]))
        return 0

    Q = Congruence(G)
    C = [sorted(i for i in Q.B if color(i) == t) for t in range(2 if good else 3)]
    need(all(Q.test(w) for w in C) and sum(map(len, C)) == len(Q.B), "invalid partition witness")
    return C


def shell(G):
    delta = sorted([i, a, k] for (i, a), k in G.rows.items())
    incoming = sorted(
        [x, a, v]
        for (x, a), v in Counter(
            (y, a) for u, row in G.steps.items() for a, (e, y) in row.items()
        ).items()
    )
    return dict(
        owners=fingerprint(G.owners),
        bit=fingerprint(G.bit),
        ranks=fingerprint({x: len(c) for x, c in G.config.items()}),
        domains=fingerprint({x: sorted(row) for x, row in G.steps.items()}),
        incoming=fingerprint(incoming),
        controller=fingerprint(delta),
    )


def data(G, C):
    return dict(
        events=[
            dict(action=a, past=sorted(G.past[e]), concurrent=sorted(G.co.get(e, ())))
            for e, a in enumerate(G.names)
        ],
        cuts={
            x: dict(events=sorted(G.config[x]), bit=G.bit[x], labels=G.owners[x], moves=G.steps[x])
            for x in sorted(G.config)
        },
        pure_directions=C,
        updates=sorted([i, a, k] for (i, a), k in G.rows.items()),
    )


def case(G, r, table=False, deep=True):
    v = G.validate()
    cost = G.controller()
    guards = rigidity(G)
    C = coloring(G, r)
    F = symbolic(G)
    N = Counter(map(len, F))
    if deep:
        old = verify_faces(G, G.short and r <= 4)
        core = {frozenset(f) for f in old.pop("forbidden")}
        need(core == {f for f in F if all(i[0] in "HBD" for i in f)}, "core disagreement")
        P = induced(G)
        need(P == {f for f in F if all(i.startswith("H") for i in f)}, "top disagreement")
        old["induced_subsets"] = 2**G.n
        old["positive_highest"] = len(P)
        if len(G.config) < 2000:
            old["conflict_pairs"] = binary_check(G)
    else:
        old = {}
    summary = dict(
        **v,
        **cost,
        **guards,
        d=len(C),
        sizes=list(map(len, C)),
        forbidden=sorted(N.items()),
        proof=old,
        selections_sha256=fingerprint(C),
        forbidden_sha256=fingerprint(sorted(sorted(f) for f in F)),
    )
    if table:
        summary["structure"] = data(G, C)
    return summary, F


def compare(r=3, five=False, table=False, deep=True, spine=False):
    n, L = complete(r)
    A = make(n, L, not five, False, spine=spine)
    B = make(n, L, not five, True, spine=spine)
    w, F = case(A, r, table, deep)
    z, D = case(B, r, table, deep)
    X = shell(A)
    need(X == shell(B) and A.rows == B.rows, "observations or update changed")
    need(
        A.owners == B.owners
        and A.bit == B.bit
        and all(v.keys() == B.steps[k].keys() for k, v in A.steps.items()),
        "named points differ",
    )
    diff = sorted(
        [x, a, y, B.steps[x][a][1]]
        for x in A.steps
        for a, (_, y) in A.steps[x].items()
        if y != B.steps[x][a][1]
    )
    need(
        len(diff) == 2 and diff[0][1] == diff[1][1] and diff[0][2:] == diff[1][2:][::-1],
        "not two targets",
    )
    b = len(next(iter(A.words.values())))
    need(
        D < F and len(F - D) == b ** r and all(len(v) == r for v in F - D),
        "unexpected first discrepancy",
    )
    need(A.route == B.route, "changed route")
    if spine:
        need(
            {k for x, a, y, k in A.route} == {k for k in A.blocks() if k[0] in "HBD"},
            "missing active block",
        )
    return dict(
        n=n,
        route=A.route,
        arity=r,
        word_length=b,
        deleted=len(F - D),
        changed=diff,
        same=X,
        before=w,
        after=z,
    )


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument(
        "--order", type=int, default=3, help="uniform arity, >=3; examples grow combinatorially"
    )
    a.add_argument("--five", action="store_true", help="fixed five-symbol alphabet")
    a.add_argument("--spine", action="store_true", help="include a path through all core blocks")
    a.add_argument(
        "--table", action="store_true", help="include the full pair of labelled prime structures"
    )
    arg = a.parse_args()
    print(json.dumps(compare(arg.order, arg.five, arg.table, spine=arg.spine), sort_keys=True))
