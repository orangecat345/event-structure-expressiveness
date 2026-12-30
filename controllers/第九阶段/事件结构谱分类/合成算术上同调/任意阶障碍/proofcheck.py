"""Check real observations, forced common words, and exact pure partition closure.
Nothing in the closure oracle sees the incidence list of the hypergraph."""

from prime_task import need
from collections import defaultdict, Counter
from itertools import combinations


def via(G, x, word):
    for a in word:
        x = G.steps[x][a][1]
    return x


def rigidity(G):
    U = G.blocks()
    core = set(G.main)
    facts = set()
    for k, g in U.items():
        if g & core:
            need(g <= core and any(G.owners[x] == (k,) for x in g), "no private anchor")
        elif k == "U":
            need(all(G.bit[x] == 0 for x in g), "zero marker")
            if G.short:
                need(all(G.bit[via(G, x, ["d"])] for x in g), "short separator")
            else:
                for a in range(4):
                    need(all(G.bit[via(G, x, [a])] for x in g), "bottom")
                    need(
                        any(via(G, x, [a]) in U["T1"] and G.steps[via(G, x, [a])] for x in g),
                        "unforced terminal",
                    )
        elif k.startswith("T"):
            need(any(G.steps[x] or G.short for x in g), "no full tag")
        else:
            raise AssertionError(k)
    for k, g in U.items():
        if not k.startswith("T"):
            continue
        j = int(k[1:])
        for x in g:
            need(G.bit[x] == 1, "tag output")
            if G.short:
                need(j == 1 and not G.steps[x], "short leaf")
            elif G.steps[x]:
                y = via(G, x, [0])
                need(
                    y in U["U" if j == 1 else "T" + str(j // 2)] and (j == 1 or G.steps[y]), "tag spine"
                )
                z = via(G, x, [1])
                need(G.bit[z] == int(j > 1 and j % 2 == 1), "tag bit")
            else:
                need(k == "T1", "truncated high tag")
    if not G.short:
        for x in G.config:
            for a, (e, y) in G.steps[x].items():
                if G.bit[y] and not G.steps[y]:
                    need(x in U["U"] and a in range(4), "unforced terminal")
    signatures = {}
    private = {}
    for x in G.main:
        h = G.owners[x]
        need(G.bit[x] == 0, "wrong main color")
        if G.short:
            need(G.bit[via(G, x, ["d"])] == 0, "bottom separation")
            v = tuple(G.bit[via(G, x, [a])] for a in sorted(G.steps[x]) if a.startswith("test"))
            side = "side"
        else:
            need(
                any(a in range(4) and not G.bit[y] for a, (_, y) in G.steps[x].items()), "ordinary vs U"
            )
            u = via(G, x, [4])
            need(G.steps[u] and G.bit[u], "truncated group")
            v = G.owners[u][0]
            side = 1
        name = G.groups[h[0]]
        need(signatures.setdefault(v, name) == name, "group tag collision")
        if not (len(h) == 1 and h[0][0] in "HB"):
            continue
        o = G.bit[via(G, x, [side])]
        need(private.setdefault((name, o), h[0]) == h[0], "private collision")
    for x, y, a, u, v, k in G.forced:
        need(G.owners[x] == G.owners[y] and len(G.owners[x]) == 1 and G.owners[v] == (k,), "free choice")
        need(via(G, x, G.words[a]) == u and via(G, y, G.words[a]) == v, "wrong forcing word")
        facts.add((u, k))
    need(facts == {(x, k) for x, J in G.owners.items() if len(J) > 1 for k in J}, "unforced double")
    return dict(private_labels=len(U), tags=len(signatures), forced_incidences=len(facts))


class Congruence:
    """Least equivalence stable under common legal updates. Failure is a class
    whose members have no single owner. No assumed arity cap."""

    def __init__(self, G, main_only=False):
        self.G = G
        V = G.main if main_only else G.config
        at = {x: i for i, x in enumerate(V)}
        self.members = [[at[x] for x in g if x in at] for g in G.blocks().values()]
        self.B = dict(zip(G.blocks(), self.members))
        self.S = [frozenset(G.owners[x]) for x in V]
        self.M = [{a: at[y] for a, (_, y) in G.steps[x].items() if y in at} for x in V]

    def test(self, selected):
        # Copy-on-write for the action maps, without mutation of the graph.
        D = self.S.copy()
        M = self.M.copy()
        R = list(range(len(D)))
        size = [1] * len(D)

        def f(x):
            while R[x] != x:
                R[x] = R[R[x]]
                x = R[x]
            return x

        queue = [(L[0], v) for i in selected for L in [self.B[i]] for v in L[1:]]
        while queue:
            x, y = queue.pop()
            u, v = f(x), f(y)
            if u == v:
                continue
            if size[u] < size[v]:
                u, v = v, u
            R[v] = u
            size[u] += size[v]
            D[u] = D[u] & D[v]
            if not D[u]:
                return False
            queue.extend((M[u][a], m) for a, m in M[v].items() if a in M[u])
            M[u] = M[u] | M[v]
        return True


def antichain(L):
    W = []
    for e in sorted(set(L), key=lambda s: (-len(s), sorted(s))):
        if not any(e <= g for g in W):
            W.append(e)
    return W


def maximal(V, F):
    W = [frozenset(V)]
    for S in F:
        W = antichain(t for e in W for t in ([e] if not S <= e else [e - {x} for x in S]))
    return W


def discover(test, V):
    """Grow the list of forbidden sets using only yes/no pure feasibility."""
    F = []
    seen = {}
    W = [frozenset(V)]

    def ok(h):
        if h not in seen:
            seen[h] = test(h)
        return seen[h]

    while True:
        X = next((x for x in W if not ok(x)), None)
        if X is None:
            return set(F), W, len(seen)
        for k in sorted(X):
            if not ok(X - {k}):
                X = X - {k}
        F.append(X)
        W = antichain(t for e in W for t in ([e] if not X <= e else [e - {i} for i in X]))


def predicted(G):
    R = []
    for t, e in enumerate(G.edges):
        R.extend([frozenset(["H" + str(e[0]), j]) for j in ["B" + str(e[0]), "D" + str(t)]])
        if t not in G.disabled:
            R.append(frozenset(f"H{i}" for i in e))
    return {e for e in R if not any(a < e for a in R)}


def verify_faces(G, discover_all=False):
    F = predicted(G)
    K = G.blocks()
    active = {h for h in K if h[0] in "HBD"}
    test = Congruence(G, True).test
    if discover_all:
        A, W, count = discover(test, active)
        need(A == F, ("mismatch", A - F, F - A))
    else:
        count = 0
        W = maximal(active, F)
    # Necessity on a selected forbidden core. Sufficiency on extended
    # maximal faces: include every prefix whose source block was selected.
    part = Congruence(G).test if G.short or len(W) <= 8 else test
    need(all(not part(f) for f in F), "false obstruction")
    for v in W:
        u = {i for i in K if G.anchor.get(i, i) not in active or G.anchor.get(i, i) in v}
        need(part(u), "extension fails")
    need(all(any(f - {i} <= u for u in W) for f in F for i in f), "not minimal")
    return dict(
        forbidden=sorted(sorted(f) for f in F),
        facets=len(W),
        oracle_calls=count,
        uncontracted=G.short or len(W) <= 8,
    )
