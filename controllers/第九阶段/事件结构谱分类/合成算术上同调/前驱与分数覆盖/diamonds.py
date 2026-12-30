"""Prime realizations of the quota problem. Switches operate on whole
paired cubes. A configuration is an actual downward closed conflict-free
set. There is no reset loop or external sensor in the prime factor."""

from layered import specs, graphs, mask, cells, rows, need, off, fingerprint
from prime import EventSet


def bitpair():
    L, R = graphs()
    return tuple(specs(6, 2, R["active"], S["active"]) for S in [L, R])


def hprime(S):
    w = S["w"]
    U = S["slots"]
    m = max([0] + [w - g.bit_count() for g in U])
    return 2 * w + 7 + 2 * len(U) * (2**w - w - 1) + m + sum(g.bit_count() < w for g in U)


def cube(G, S, g, s):
    w = S["w"]
    V = list(cells(g))
    k = len(V)
    names = [f"a{i}" for i in V] + [f"pad{s}_{j}" for j in range(1, w - k + 1)]

    def point(pos):
        missing = [i for i, b in enumerate(pos) if not b]
        if not missing:
            return (
                (f"e{g}", ["P"] + [f"D{j}" for j in range(1, w - k + 1)]) if not s else (f"E{g}", ["P"])
            )
        if len(missing) == 1:
            i = missing[0]
            real = i < k
            b = s ^ int(real and off(g, V[i], S["active"]))
            group = "H0" if real and b == 0 else "H1" if k == w else f"W{g}"
            return f"arm{g}_{b}_{i}", [group]
        t = f"C{g}_{s}_{mask(missing)}"
        return t, [t]

    u, h = point([0] * w)
    p = G.choice(u, h)
    G.grid(p, [[v] for v in names], point)


def plant(S):
    n = S["n"]
    w = S["w"]
    N = range(n)
    G = EventSet()
    # Forced mutually incompatible witnesses and a root marker.
    for j in range(w):
        for k in ["H", "F"]:
            G.choice(f"private{k}{j}", [f"{k}{j}"])
    for j in range(1, 1 + max([0] + [w - g.bit_count() for g in S["slots"]])):
        G.choice(f"privateD{j}", [f"D{j}"])
    G.choice("u", ["U"])
    G.choice("y*", ["Q"])
    p = G.choice("mark", ["S"])
    # H0 alone forces the marked T pair even when the edge list is empty.
    M = {(1, 0): ("markA", ["H0"]), (0, 1): ("markB", ["H1"]), (1, 1): ("markZ", ["T", "U"])}
    G.grid(p, [["left"], ["right"]], lambda z: M[z])
    G.choice("markC", ["H0"])
    G.after("markC", "right", "markT", ["T"])
    for v in N:

        def point(z):
            i, j = z
            if not j:
                return f"L{v}_{i}", [f"H{i}"]
            return f"B{v}_{i}", [f"F{k}" for k in range(i + 1)]

        x = G.choice(*point((0, 0)))
        B = G.grid(x, [[f"run{v}_{i}" for i in range(1, w)], [f"flip{v}"]], point)
        t = B[w - 1, 1]
        M = {
            (1, 0): (f"y{v}", ["Q"]),
            (0, 1): (f"r{v}", [f"H{j}" for j in range(w)]),
            (1, 1): (f"x{v}", ["P"]),
        }
        G.grid(t, [[f"a{v}"], [f"d{v}"]], lambda z: M[z])
        # All other H rows are unable to deliver an unblocked x_v.
        for j in range(1, w):
            q = G.choice(f"m{v}_{j}", [f"H{j}"])
            G.after(q, f"a{v}", f"pH{v}_{j}", ["P"])
    for v in N:
        for y in ["y*"] + [f"y{i}" for i in N if i != v]:
            G.after(y, f"d{v}", f"pQ{v}_{y}", ["P"])
    for g in S["slots"]:
        for s in range(2):
            cube(G, S, g, s)
    for v in N:
        for x, H in list(G.owner.items()):
            if H != ("P",) or not x.startswith(("x", "pH", "pQ")):
                continue
            if x == f"x{v}":
                G.after(x, f"b{v}", f"z{v}", ["T", "U"])
            else:
                G.after(x, f"b{v}", f"t{v}_{x}", ["T"])
    info = G.diagnose()
    task = G.export(S)
    need(len(task["blocks"]) == hprime(S), "prime block count")
    return G, task, info


def change(A, B):
    for key in ("root", "output", "blocks", "target"):
        need(A[key] == B[key], key)
    D = A["edges"]
    E = B["edges"]
    need(set(D) == set(E) and all(set(D[x]) == set(E[x]) for x in D), "inputs")
    moves = sorted([x, a, y, E[x][a]] for x in D for a, y in D[x].items() if E[x][a] != y)
    S = A["spec"]
    need(len(moves) == 2 * S["w"] * len(set(S["active"]) ^ set(B["spec"]["active"])), "paired cubes")
    return moves


def independent_cut(T):
    # With no requirement to exhibit every maximal compatible set, use
    # a partition. All private anchors are pairwise distinguishable.
    B = T["blocks"]
    D = T["edges"]
    R = {x: [] for x in D}  # all possible owners
    for k, X in B.items():
        for x in X:
            R[x].append(k)
    M = {x: next((k for k in ["F0", "H0", "T", "P"] if k in H), H[0]) for x, H in R.items()}
    used = set(M.values())
    need(used == set(B), "free packing")
    for k in used:
        for a, F in rows(D, [x for x in D if M[x] == k]).items():
            need(len({M[y] for y in F}) == 1, ("free update", k, a, F))
    return M


def audit_map(G, T):
    H = T["blocks"]
    D = T["edges"]
    S = T["spec"]
    w = S["w"]
    Z = G.owner
    need(max(map(len, Z.values())) == w, "width")
    need(all((k,) in Z.values() for k in H), "private marker")
    multiset = set(Z.values())
    # The family of non-singleton owner sets is laminar on four groups.
    for a in multiset:
        for b in multiset:
            if set(a) & set(b):
                need(set(a) <= set(b) or set(b) <= set(a), "Helly")
    for k, F in H.items():
        need(len({G.out[x] for x in F}) == 1, "readout")
        for a, U in rows(D, F).items():
            need(set.intersection(*(set(Z[y]) for y in U)), ("closure", k, a, U))
    # Probe outcomes separate all incompatible owner types, with one
    # type-specific decision per conflicting pair of owner sets.
    reports = {}
    for x in D:
        if G.owner[x] in [("test",), ("stop",)]:
            continue
        record = {a: G.out[y] for a, y in D[x].items() if a.startswith(("bit", "ask")) or a == "done"}
        need(record == reports.setdefault(Z[x], record) and record["done"] == 0, "probe")
    for A, f in reports.items():
        for B, g in reports.items():
            if set(A).isdisjoint(B):
                need(any(f[a] != g[a] for a in set(f) & set(g)), "private test")
    need(
        all(G.out[p] == 0 and G.out[D[p]["done"]] == 1 for p in H["test"])
        and all(G.out[p] == 1 for p in H["stop"]),
        "test witness",
    )
    # The entire antecedent of x_i is a single concurrent square, the
    # service z_i a unique, immediately following occurrence.
    back = {x: [] for x in D}
    for x, L in D.items():
        for a, z in L.items():
            back[z].append((x, a))
    F = {k: rows(D, Y) for k, Y in H.items()}
    P = []
    for i in range(S["n"]):
        x = f"x{i}"
        a = f"a{i}"
        r = f"r{i}"
        y = f"y{i}"
        d = f"d{i}"
        z = f"z{i}"
        b = f"b{i}"
        need(back[z] == [(x, b)] and set(back[x]) == {(r, a), (y, d)}, "last arrivals")
        need(len(Z[r]) == w and Z[x] == ("P",) and Z[y] == ("Q",), "profile")

        def permits(Y):
            return all("U" in Z[D[q][b]] for q in Y if b in D[q])

        need(not permits(H["P"]) and permits(F["H0"][a]), "entrance")
        need(all(not permits(F[k][a]) for k in Z[r] if k != "H0"), "source blocker")
        need({p for p in H["Q"] if permits([D[p][d]])} == {y}, "fallback")
        need({p for p in H["P"] if p.startswith("x") and permits([p])} == {x}, "exclusive")
        P.append(F["H0"][a])
    V = set().union(*P)
    effective = []
    for t in V:
        used = {i for i, U in enumerate(P) if t in U}
        space = w - len(Z[t])
        if len(used) > space:
            need(len(used) == space + 1, "capacity")
            effective.append(mask(used))
    need(sorted(effective) == list(S["active"]), "resource detection")
    return dict(profiles=len(multiset), free=fingerprint(independent_cut(T)), required=sorted(effective))
