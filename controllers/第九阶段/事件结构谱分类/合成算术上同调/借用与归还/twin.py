"""A common one-bit controller for 2+B^2 and 3B, B=U(4,2).
All cross-component pairs are present. Only triples can switch."""

from pathlib import Path
from itertools import combinations, product
from collections import Counter
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "方向数与渐近谱"))
from realization import make, replace, symbolic, rigidity, Congruence, shell, fingerprint, need


def part(i):
    return 0 if i < 16 else 1 if i < 20 else 2


def old(i, left):
    c = part(i)
    if left:
        return (0, i // 4, i % 4) if c == 0 else (c,)
    return c, i % 4


def bad(S):
    return len({w[0] for w in S}) > 1 or any(len({w[i] for w in S}) > 2 for i in range(1, len(S[0])))


def setup():
    V = list(range(24))
    U = [z for z in combinations(V, 3) if len(set(map(part, z))) == 1]
    R = [z for z in combinations(V, 2) if len(set(map(part, z))) == 2]
    A, B = [{j for j, g in enumerate(U) if bad([old(i, s) for i in g])} for s in (True, False)]
    need((len(U), len(R), len(A), len(B), len(A ^ B)) == (568, 144, 416, 264, 168), "switches")
    return U, R, A, B


def trial(left):
    U, R, A, B = setup()
    G = make(24, U + R, switch=set(range(len(U))))
    replace(G, A if left else B)
    tables = {**G.validate(), **G.controller(), **rigidity(G)}
    F = symbolic(G)

    def proj(w):
        if w[0] == "H":
            return old(int(w[1:]), left)
        if w[0] in "BD":
            j = int(w[1:])
            i = j if w[0] == "B" else G.edges[j][0]
            return old(16 if part(i) == 0 else 0, left)
        return old(0, left)

    need(all(bad([proj(k) for k in f]) for f in F), "quotient map")
    section = {}
    for i in range(24):
        section.setdefault(old(i, left), f"H{i}")
    for r in (2, 3):
        for J in combinations(section, r):
            if bad(J):
                names = {section[j] for j in J}
                need(any(f <= names for f in F), "missing section")
    coloring = {j: tuple([j[0]] + [i // 2 for i in j[1:]]) for j in section}
    D = Congruence(G)
    cols = set(coloring.values())
    need(
        len(cols) == 6 and all(D.test([a for a in D.B if coloring[proj(a)] == c]) for c in cols),
        "colors",
    )
    # An integral counting witness scaled by 4. Use one representative
    # per quotient vertex. For B^d each vertex has mass 1 / 2^d.
    dual = {y: 4 // 2 ** (len(y) - 1) for y in section}
    need(sum(dual.values()) == 24, "dual sum")
    for c in range(3):
        W = [y for y in section if y[0] == c]
        d = len(W[0]) - 1
        for f in product(list(combinations(range(4), 2)), repeat=d):
            need(sum(dual[(c,) + x] for x in product(*f)) == 4, "capacity")
    return dict(
        shell=shell(G),
        **tables,
        forbidden=sorted(Counter(map(len, F)).items()),
        quotient=len(section),
        colors=len(cols),
        obstructions=fingerprint(sorted(sorted(f) for f in F)),
    )


def pair():
    X = trial(True)
    Y = trial(False)
    need(X["shell"] == Y["shell"], "different controllers")
    need(all(X[k] == Y[k] for k in ("codes", "points", "rows", "incidences", "steps", "events")), "size")
    return dict(first=X, second=Y, changed=336)


if __name__ == "__main__":
    print(json.dumps(pair(), sort_keys=True))
