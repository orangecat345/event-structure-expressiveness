"""Independent replay of an exported table. No imports from the generator."""

import json, sys, hashlib
from collections import Counter, defaultdict


def require(a, msg):
    if not a:
        raise ValueError(msg)


def audit(J):
    G = J["task"]
    M = {k: frozenset(x) for k, x in G["blocks"].items()}
    D = G["edges"]
    w = G["spec"]["w"]
    n = G["spec"]["n"]
    q = J["codes"]
    env = J["environment"]
    r = len(env)
    require(r > 0 and set(D) == set().union(*M.values()), "universe")
    require(
        set(D) == G["output"].keys()
        and all(0 <= t < r and a.startswith("@") for A in env for a, t in A.items()),
        "environment domains",
    )
    require(all(not a.startswith("@") for L in D.values() for a in L), "shared names")
    for j in range(r):
        old = {j}
        while True:
            z = old | set(y for x in old for y in env[x].values())
            if z == old:
                break
            old = z
        require(len(old) == r, "not strongly connected")
    # No use of generated support claims while exploring reachable tuples.
    traces = [(G["root"], 0, J["reset"])]
    seen = set(traces)
    observed = defaultdict(set)
    rows = defaultdict(set)
    mult = Counter()
    arrival = defaultdict(set)
    for x, l, c in traces:
        Z = q[c]
        require(Z["layer"] == l and Z["bit"] == G["output"][x], "bad observation")
        observed[c].add(x)
        mult[x, l] += 1
        for moves, physical in ((D[x], True), (env[l], False)):
            for a, y in moves.items():
                d = Z["step"][a]
                rows[c].add(a)
                if physical:
                    t = y, l, d
                    if a.startswith("b") and a[1:].isdigit() and y == "z" + a[1:]:
                        arrival[int(a[1:])].add((l, d))
                else:
                    t = x, y, d
                if t not in seen:
                    traces.append(t)
                    seen.add(t)
    require(set(q) == set(observed) and len(mult) == len(D) * r, "unreachable")
    require(max(mult.values()) <= w, "width")
    for c, A in q.items():
        require(
            observed[c] == set(A["support"]) and len(observed[c]) == len(A["support"]), "inexact support"
        )
        require(rows[c] == A["step"].keys(), "extra or missing transition")
    require(
        all(not A < B for A in M.values() for B in M.values()) and len(set(M.values())) == len(M),
        "antichain",
    )
    for l in range(r):
        U = {frozenset(observed[k]) for k, A in q.items() if A["layer"] == l}
        require({x for x in U if not any(x < y for y in U)} == set(M.values()), "missing maximum")
    opts = J["opt"]
    counts = [len({l for l, c in arrival[v] if observed[c] == M[G["target"]]}) for v in range(n)]
    require(
        len(opts["loads"]) == n and all(1 <= a <= b for a, b in zip(opts["loads"], counts)),
        "entrance quota",
    )
    require(
        r == opts["layers"] and len(q) == opts["codes"] and (len(q) - 1).bit_length() == opts["bits"],
        "wrong price label",
    )
    return dict(
        states=len(D),
        layers=r,
        codes=len(q),
        width=max(mult.values()),
        loads=counts,
        reachable=len(seen),
        updates=sum(map(len, rows.values())),
        sha256=hashlib.sha256(json.dumps(J, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
    )


if __name__ == "__main__":
    print(json.dumps(audit(json.load(sys.stdin)), sort_keys=True))
