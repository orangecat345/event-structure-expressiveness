"""Produce a deterministic controller for one of the 52 base representatives
and the specified local registration choices. --table outputs the actual table.
For a fixed physical cut the code is determined by the input history."""

from argparse import ArgumentParser
from lift import loc, need
from check import maximal_sets
from bill import basic
from domain272 import explicit_plan
from constraints import bases, details, reduce_edges
from machine import theory, univ
from patches import patched
from sweep import valid
from collections import Counter
import json

DEMO = ((5, 0, 740), (5, 0, 738))


def get_case(centre, mask):
    for b, A in bases():
        if b["centre"] == centre and b["mask"] == mask:
            return b, A
    raise ValueError("choose a representative (centre, mask) from verified.json")


def plan(b, A, indices, table=False):
    E, S = basic(A)
    H, J, X = details(b, A)
    need(len(indices) == 3 and all(0 <= i < len(z.options) for i, z in zip(indices, J)), "local index")
    T = [x.options[i] for x, i in zip(J, indices)]
    M, D = patched(A, E, J, T)
    F = reduce_edges(H + list(set().union(*(x.forbidden(*s) for x, s in zip(J, T)))))
    d, C, P = valid(F)
    out = dict(
        centre=b["centre"],
        mask=b["mask"],
        indices=indices,
        options=T,
        start=next(i for i, g in enumerate(M) if 0 in g),
        price=len(M),
        directions=d or None,
        inputs=len(D),
        incidences=sum(map(len, M)),
        width=max(Counter(y for g in M for y in g).values()),
        base=S["price"],
        extra=[sorted(c) for c in M[51:]],
        clique=C,
    )
    if table:
        out.update(
            points=univ,
            blocks=[sorted(g) for g in M],
            assignment=P,
            read=[theory[min(g)] for g in M],
            transition=[[D.get((i, k)) for k in range(12)] for i in range(len(M))],
            minimal=[sorted(w) for w in F],
        )
    return out


def demo():
    b, A = get_case(556, 26)
    L, R = [plan(b, A, i, True) for i in DEMO]
    need(L["minimal"] == R["minimal"] and len(L["minimal"]) == 67, "different induced tests")
    need(
        Counter(x for g in L["blocks"][:51] for x in g)
        == Counter(x for g in R["blocks"][:51] for x in g),
        "maximal multiplicities changed",
    )
    Y = [j for j in range(51) if L["blocks"][j] != R["blocks"][j]]
    need(
        Y == [13, 36] and all(set(L["blocks"][j]) ^ set(R["blocks"][j]) == {271} for j in Y),
        "changed cut",
    )
    need(L["price"] == 51 and R["price"] == 53 and L["width"] == R["width"] == 2, "wrong example")
    for W in (L, R):
        F = [frozenset(w) for w in W["minimal"]]
        T = W["options"]
        for e in F:
            need(explicit_plan(A, T, e) is None, "missing obstruction")
        M = maximal_sets(44, F)
        for e in M:
            need(explicit_plan(A, T, e) is not None, "missing compatible family")
        W["facets"] = len(M)
        for k in ["transition", "blocks", "points", "read", "assignment"]:
            W.pop(k)
    return [L, R]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--centre", type=int, default=556)
    parser.add_argument("--mask", type=int, default=26)
    parser.add_argument("--options", nargs=3, type=int, default=DEMO[0])
    parser.add_argument("--table", action="store_true")
    parser.add_argument("--list", action="store_true", help="local choices before composition")
    a = parser.parse_args()
    b, A = get_case(a.centre, a.mask)
    if a.list:
        print(json.dumps([list(loc(A, n)) for n in range(3)]))
    else:
        print(json.dumps(plan(b, A, a.options, a.table)))
