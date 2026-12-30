"""One swapped triple, the same rational cover and signed integral lift,
contractible principal complexes and different catalytic comparisons."""

from twin import make, replace, symbolic, rigidity, Congruence, shell, fingerprint
from six_vertices import (
    pairs,
    triples,
    name,
    names,
    parse,
    topology,
    collapsible,
    invariant_factors,
    signed,
)
from derivation import simple, bits, maximal, derivation, need
from itertools import combinations
import json

common = parse("013 014 023 025 045 124 125 135 234")
first = tuple(sorted(common + parse("012")))
second = tuple(sorted(common + parse("015")))


def laws():
    plus = parse("025 124 135")
    minus = parse("125")[0]
    fractional = parse("013 045 125 234")
    need((set(plus) | set(fractional) | {minus}) <= set(common), "witness support")
    for x in bits(63):
        need(sum(bool(x & e) for e in plus) - int(bool(x & minus)) == 1, "signed witness")
        need(sum(bool(x & e) for e in fractional) == 2, "fractional witness")
    results = []
    for i, U in enumerate((first, second)):
        need(len(U) == len(set(U)) == 10 and set(U) <= set(triples), "triangles")
        need(all(sum((s & e) == e for e in U) < 4 for s in simple(6, 4)), "unintended tetrahedron")
        common3 = parse("013 025 045 124 135 234")
        need(
            set(common3) <= set(U) and all(sum(bool(x & e) for e in common3) == 3 for x in bits(63)),
            "thirds",
        )
        for f in U:
            # Each facet is usable by a true optimal fractional cover.
            good = False
            for t in range(1, 4):
                if any(
                    f in V and all(sum(bool(y & e) for e in V) == t for y in bits(63))
                    for V in combinations(U, 2 * t)
                ):
                    good = True
                    break
            need(good, "unusable triangle")
        diag = invariant_factors([[int(bool(x & e)) for e in U] for x in bits(63)])
        T = topology(U)
        need(collapsible(U) and T == dict(h1=0, h2=0, torsion=[]), "contractible")
        need(diag == [1] * 5 + [3] and signed(6, U) == 1, "incidence")
        I = derivation(maximal(pairs + U), True)
        need(I["integer"] == 3 - i and I["fractional"] == "2", "ranks")
        results.append(dict(triangles=names(U), rank=I, smith=diag, topology=T))
    return dict(
        models=results,
        positive=names(plus),
        negative=name(minus),
        fractional=names(fractional),
        thirds=names(common3),
    )


def events(U, first_side):
    E = list(combinations(range(6), 3))
    G = make(7, E + [(i, 6) for i in range(6)], switch=set(range(20)), spine=True)
    replace(G, [j for j, e in enumerate(E) if sum(1 << v for v in e) not in U])
    facts = {**G.validate(), **G.controller(), **rigidity(G)}
    K = symbolic(G)

    def proj(v):
        return int(v[1:]) if v.startswith("H") else 6

    W = {frozenset(e) for e in E if sum(1 << v for v in e) not in U}
    W.update(frozenset((i, 6)) for i in range(6))
    need(all(frozenset(map(proj, Z)) in W for Z in K), "forbidden projection")
    need(all(frozenset("H" + str(i) for i in z) in K for z in W), "section missing")
    P = Congruence(G)

    def color(i):
        if i == 6:
            return -1
        if first_side:
            return i // 2
        return int(i in {0, 1, 5})

    T = set(color(proj(v)) for v in P.B)
    need(
        len(T) == (4 if first_side else 3)
        and all(P.test([v for v in P.B if color(proj(v)) == c]) for c in T),
        "direction witnesses",
    )
    for s in range(64):
        ok = s.bit_count() < 3 or s in U
        need(P.test(["H" + str(v) for v in range(6) if s >> v & 1]) == ok, "induced principal face test")
    return dict(
        **facts,
        shell=shell(G),
        colors=len(T),
        forbidden=fingerprint(sorted(sorted(e) for e in K)),
        moves={(x, str(a)): y for x in G.main for a, (_, y) in G.steps[x].items()}
    )


def experiment():
    D = laws()
    A = events(first, True)
    B = events(second, False)
    need(A["shell"] == B["shell"], "controller")
    P = A.pop("moves")
    Q = B.pop("moves")
    need(P.keys() == Q.keys(), "protocol")
    changes = sorted([x, a, y, Q[(x, a)]] for (x, a), y in P.items() if Q[(x, a)] != y)
    need(len(changes) == 4, "wrong switch count")
    return dict(**D, first=A, second=B, changed=changes)


if __name__ == "__main__":
    print(json.dumps(experiment(), sort_keys=True))
