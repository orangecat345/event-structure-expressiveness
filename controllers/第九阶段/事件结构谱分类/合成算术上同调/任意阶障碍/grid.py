"""Realize a hypergraph on genuine configurations. Edges list their pivot first."""

from itertools import combinations
from collections import defaultdict
from prime_task import Prime, need


def complete(r):
    need(r >= 3, "arity")
    N = 2 * r - 1
    return N, list(combinations(range(N), r))


def make(n, edges, short=True, switch=None, universal=False, spine=False):
    need(
        n > 0 and all(len(e) >= 2 and len(e) == len(set(e)) and set(e) <= set(range(n)) for e in edges),
        "edges",
    )
    G = Prime()
    G.n = n
    G.edges = tuple(tuple(x) for x in edges)
    G.short = short
    G.disabled = set() if switch in (None, False) else ({0} if switch is True else set(switch))
    need(all(0 <= i < len(edges) for i in G.disabled), "unknown switch")
    G.special = {}
    G.forced = []
    G.port = {}
    # A named old point and its prescribed private block or pair of blocks.
    owner = {}
    starts = []
    diamonds = []
    paths = []
    symbols = {}

    def pt(x, *h, initial=False):
        need(x not in owner, x)
        owner[x] = h
        if initial:
            starts.append(x)
        return x

    def token(key, parity):
        if key in symbols:
            need(symbols[key] == parity, "wrong axis")
        symbols[key] = parity
        return key

    for j in range(n):
        pt(f"v{j}", f"H{j}", initial=True)
    for t, E in enumerate(edges):
        i = E[0]
        k = len(E) - 1
        H, B, D = f"H{i}", f"B{i}", f"D{t}"

        def stem(j):
            return f"{t}_{j}"

        def link(j):
            return f"u{t}_{j}"

        L = [None] + [pt("l" + stem(j), f"H{E[j]}", initial=j == 1) for j in range(1, k + 1)]
        R = [None] + [pt("r" + stem(j), f"H{E[j]}", initial=j == k) for j in range(1, k + 1)]
        X = [pt(f"x{t}_{j}", D) for j in range(k + 1)]
        u = [None] + [token(link(j), (j - 1) % 2) for j in range(1, k + 1)]
        w = token(f"m{t}", 1)
        a = pt(f"a{t}", H, B)
        b = pt(f"b{t}", B)
        c = pt(f"c{t}", H)
        p = pt(f"p{t}", H)
        q = pt(f"q{t}", H, initial=True)
        diamonds.append((L[1], u[1], w, X[0], p, a))
        for j in range(1, k):
            base = pt(f"g{t}_{j}", f"g{t}_{j}", initial=True)
            diamonds.append((base, u[j + 1], u[j], R[j], L[j + 1], X[j]))
        if universal or t in G.disabled or (switch is not None and t == 0):
            need(k >= 2, "switch needs arity >=3")
            y = pt("stub" + str(t), D)
            dest, alt = (y, X[k]) if t in G.disabled else (X[k], y)
            paths.extend([(R[k], u[k], dest), (f"v{i}", u[k], alt)])
        else:
            paths.append((R[k], u[k], X[k]))
        paths.extend([(X[k], w, b), (q, u[1], c)])
        G.special[a] = (H, B)
        G.forced.extend([(p, q, u[1], a, c, H), (X[0], X[-1], w, a, b, B)])
        G.port[t] = (i, L, R, X, u, p, q, a, b, c, w)
    G.core = owner
    G.anchor = {name: name for U in owner.values() for name in U}
    G.anchor["root"] = "root"
    if short:
        words = {k: (k,) for k in symbols}
    else:
        bitlen = max(1, (len(symbols) - 1).bit_length())
        words = {
            k: tuple(2 * p + int(j) for j in "0" + format(idx, f"0{bitlen}b"))
            for idx, (k, p) in enumerate(sorted(symbols.items()))
        }
    G.words = words
    starts.sort()
    if short:
        for x in starts:
            G.child("root", "to" + x, x, owner[x])
    else:
        bits = max(1, (len(starts) - 1).bit_length())
        for i, x in enumerate(starts):
            o = "root"
            s = ""
            for b in format(i, f"0{bits}b"):
                s += b
                z = x if len(s) == bits else "n" + s
                if z not in G.config:
                    G.child(o, 2 * int(b), z, owner.get(z, (z,)))
                o = z

    def middle(x, P, Q=()):
        # Orient a partial rectangle by the two disjoint subalphabets.
        (h,) = owner[x]
        if Q and P[0] > Q[0]:
            P, Q = Q, P
        t = "M" + h + "/" + "".join(map(str, P)) + "." + "".join(map(str, Q))
        G.anchor[t] = h
        return ("f" + str(len(G.config)), (t,))

    for x, a, b, y, z, w in diamonds:
        P, Q = words[a], words[b]

        def corner(i, j):
            if i == len(P) and j == len(Q):
                return w, owner[w]
            if i == len(P):
                return middle(y, Q[:j]) if j else (y, owner[y])
            if j == len(Q):
                return middle(z, P[:i]) if i else (z, owner[z])
            return middle(x, P[:i], Q[:j]) if i else middle(x, Q[:j])

        G.rectangle(x, P, Q, corner)
    for x, a, y in paths:
        u = x
        for i, z in enumerate(words[a], 1):
            v, h = (y, owner[y]) if i == len(words[a]) else middle(x, words[a][:i])
            G.child(u, z, v, h)
            u = v
    need(set(owner) <= set(G.config), "missing original point")
    G.route = []
    if spine:
        # One representative of each old block lies on a common finite path.
        # In the five-letter encoding put a non-H block after every H block.
        active = sorted(i for i in G.blocks() if i[0] in "HBD")
        H = [k for k in active if k.startswith("H")]
        J = [k for k in active if not k.startswith("H")]
        order = active
        if not short:
            need(len(H) <= len(J), "route requires enough separators")
            order = [x for p in zip(H, J) for x in p] + J[len(H) :]
        x = "root"
        for i, k in enumerate(order):
            a = "visit" if short else (1 if x == "root" or G.owners[x][0].startswith("H") else 0)
            y = pt("route" + k, k)
            G.child(x, a, y, (k,))
            G.route.append([x, a, y, k])
            x = y
        if not short:
            target = dict(zip(H, J))
            for x, U in list(owner.items()):
                if len(U) == 1 and U[0] in target and 1 not in G.steps[x]:
                    z = pt("pad" + x, target[U[0]])
                    G.child(x, 1, z, (target[U[0]],))
    G.main = tuple(sorted(G.config))
    # All main points still have output 0. A pair (H_v,B_v) shares group v.
    groups = {k: ("H" + k[1:] if k.startswith("B") else k) for k in G.blocks()}
    G.groups = groups
    G.tag = {k: i + 1 for i, k in enumerate(sorted(set(groups.values())))}
    for x in G.main:
        need(len({groups[t] for t in G.owners[x]}) == 1, "more than one tag")
    if short:
        short_probes(G)
    else:
        five_probes(G)
    return G


def short_probes(G):
    def mark(x, a, bit):
        y = x + "_" + a
        G.child(x, a, y, ("T1",) if bit else ("U",), int(bit))
        if not bit:
            G.child(y, "d", y + "_", ("T1",), 1)

    for x in G.main:
        H = G.owners[x]
        mark(x, "d", 0)
        b = G.tag[G.groups[H[0]]]
        for i in range(len(G.tag).bit_length()):
            mark(x, "test" + str(i), (b >> i) & 1)
        if len(H) == 1 and H[0][0] in "HB":
            mark(x, "side", H[0][0] == "B")


def five_probes(G):
    # 0,1 and 2,3 encode the two independent chains. 4 asks for a group.
    # All T_j have output 1. U has output 0, distinguished by a main input.
    def add(x, a, i):
        y = "_" + str(len(G.config))
        return G.child(x, a, y, ("T" + str(i) if i else "U",), int(i > 0))

    def bottom(x, a, calibrate=False):
        y = add(x, a, 0)
        for j in range(4):
            if calibrate:
                tag(y, j, 1)
            else:
                add(y, j, 1)

    def tag(x, a, i):
        y = add(x, a, i)
        if i == 1:
            bottom(y, 0)
        else:
            tag(y, 0, i // 2)
        if i == 1 or i % 2 == 0:
            bottom(y, 1)
        else:
            tag(y, 1, 1)

    for x in G.main:
        H = G.owners[x]
        tag(x, 4, G.tag[G.groups[H[0]]])
        if x in G.core or x == "root":
            bottom(x, 3, x == "root")
            if len(H) == 1 and H[0][0] in "HB":
                if H[0][0] == "B":
                    tag(x, 1, 1)
                elif 1 not in G.steps[x]:
                    bottom(x, 1)
