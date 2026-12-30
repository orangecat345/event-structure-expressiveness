"""Recover the feasibility complex of the displayed blocks directly
from common actions. Also audit each instance's path to its marked output."""

from itertools import combinations
from collections import defaultdict
from layered import need, classof, purebad, rows, demand


class Closure:
    def __init__(self, task):
        H = task["blocks"]
        self.blocks = H
        self.data = {x: dict(L) for x, L in task["edges"].items()}
        self.owner = {x: set() for x in self.data}
        for k, M in H.items():
            for x in M:
                self.owner[x].add(k)
        self.bit = task["output"]

    def check(self, names):
        todo = []
        for k in names:
            B = self.blocks[k]
            todo.extend((B[0], y) for y in B[1:])
        root = {}
        D = {}
        W = {}

        def find(x):
            while x in root:
                x = root[x]
            return x

        while todo:
            x, y = map(find, todo.pop())
            if x == y:
                continue
            U = W.get(x, self.owner[x]) & W.get(y, self.owner[y])
            if not U or self.bit[x] != self.bit[y]:
                return False
            W[x] = U
            root[y] = x
            if x not in D:
                D[x] = dict(self.data[x])
            F = D[x]
            G = D.get(y, self.data[y])
            for a, z in G.items():
                if a in F:
                    todo.append((F[a], z))
                else:
                    F[a] = z
        return True

    def proof(self, w, exhaust=False):
        names = sorted(self.blocks)
        groups = defaultdict(list)
        pairs = []
        for k, g in combinations(names, 2):
            if purebad(k, g):
                need(not self.check([k, g]), "missed pair")
                pairs.append([k, g])
        for x in names:
            if x != "S":
                groups[classof(x)].append(x)
        maximal = []
        clique = []
        for j, L in sorted(groups.items()):
            src = sorted(a for a in L if a.startswith("H"))
            rest = ["S"] + sorted(a for a in L if a not in src)
            choices = [rest + [u] for u in src] or [rest]
            for F in choices:
                need(
                    all(not purebad(x, y) for x, y in combinations(F, 2)) and self.check(F),
                    "illegal face",
                )
                maximal.append(F)
            clique += src or [rest[-1]]
        need(
            len(maximal) == len(clique) == w * (w - 1) + 1
            and all(purebad(x, y) for x, y in combinations(clique, 2)),
            "direction count",
        )
        if exhaust:
            for s in range(1 << len(names)):
                F = {v for i, v in enumerate(names) if s >> i & 1}
                need(self.check(F) == any(F <= set(e) for e in maximal), "full closure")
        return dict(
            forbidden=pairs,
            facets=maximal,
            clique=clique,
            coloring=len(maximal),
            subsets=1 << len(names) if exhaust else None,
        )


def extract(task):
    """Compute all possible last physical entrances. At saturated sources
    retain the whole action image. At other sources keep all y-predecessors
    allowed by the common row. This is not an optimal-controller search."""
    D = task["edges"]
    F = {h: set(A) for h, A in task["blocks"].items()}
    n = task["spec"]["n"]
    w = task["spec"]["w"]
    u = task["target"]
    inv = defaultdict(list)
    for x, L in D.items():
        for a, y in L.items():
            inv[y].append((x, a))
    owner = {x: {h for h, A in F.items() if x in A} for x in D}
    images = {k: rows(D, F[k]) for k in F}
    V = []
    for v in range(n):
        z = f"z{v}"
        x = f"x{v}"
        y = f"y{v}"
        last = []
        need(len(owner[z]) == w, "open destination")
        for e, a in inv[z]:
            if len(owner[e]) == w:
                need(all(not images[k][a] <= F[u] for k in owner[e]), "shortcut")
            else:
                last.append((e, a))
        need(last == [(x, f"b{v}")] and owner[x] == {"P"}, "service")
        can = {vtx for vtx in F["P"] if D[vtx].get(f"b{v}", z) in F[u]}
        need(
            "x*" not in can and x in can and not any(k.startswith("x") and k != x for k in can),
            "non-exclusive",
        )
        carry = set()
        small = []
        for e, a in inv[x]:
            if len(owner[e]) == w:
                for k in owner[e]:
                    J = images[k][a]
                    if J <= can:
                        carry.add(J)
            else:
                need(owner[e] == {"Q"}, "unexpected route")
                W = {p for p in F["Q"] if D[p].get(a, x) in can}
                small.append((e, a, W))
        need(small == [(y, f"d{v}", {y})] and len(carry) == 1, "unpaid shortcut")
        X = next(iter(carry))
        need(X == demand(task["spec"], v), "wrong source load")
        V.append(X)
    bad = set()
    for p, K in owner.items():
        m = w - len(K)
        use = [i for i, A in enumerate(V) if p in A]
        for s in combinations(use, m + 1):
            bad.add(sum(1 << i for i in s))
    need(bad == set(task["spec"]["active"]), "forbidden load")
    return dict(active=sorted(bad), requests=[sorted(A) for A in V])
