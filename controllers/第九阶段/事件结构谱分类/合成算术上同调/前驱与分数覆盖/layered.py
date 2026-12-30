"""A family of finite partial input machines. The switch for an edge
changes exactly one transition target. No environment is built here."""

from itertools import combinations
from hashlib import sha256
from collections import defaultdict, Counter
import json


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def frozen(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode()


def fingerprint(obj):
    return sha256(frozen(obj)).hexdigest()


def cells(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def mask(a):
    return sum(1 << i for i in a)


def uniform(n, k):
    return tuple(sorted(mask(a) for a in combinations(range(n), k)))


def word(i):
    return "".join(map(str, cells(i)))


def parse(s):
    return tuple(sorted(mask(map(int, z)) for z in s.split()))


def specs(n, w, slots, active):
    U = tuple(sorted(slots))
    B = tuple(sorted(active))
    need(
        n >= 1
        and w >= 2
        and all(0 < g < 1 << n and 2 <= g.bit_count() <= w for g in U)
        and len(set(U)) == len(U)
        and set(B) <= set(U)
        and len(set(B)) == len(B),
        "edge universe",
    )
    return dict(n=n, w=w, slots=U, active=B)


def off(g, v, B):
    # Exactly one incident transition is redirected when g is disabled.
    return g not in B and v == g.bit_length() - 1


def demand(S, v):
    return frozenset(
        [f"x{v}"] + [f"e{g}" for g in S["slots"] if (g >> v) & 1 and not off(g, v, S["active"])]
    )


def branch(j, l):
    return f"H{j}_{l}"


def make(S, diagnose=True):
    n = S["n"]
    w = S["w"]
    V = range(n)
    U = S["slots"]
    B = set(S["active"])
    root = "s"
    Uid = f"T{w-1}"  # marker block
    t = "t0"
    P = {"x*"} | {f"x{i}" for i in V} | {f"e{g}" for g in U}
    Q = {"y*"} | {f"y{i}" for i in V}
    Z = {f"z{i}" for i in V}
    M = {"S": {root}, "P": P, "Q": Q}
    for j in range(w):
        M[f"T{j}"] = Z | {f"t{j}"} | {f"e{g}" for g in U if 1 <= j <= w - g.bit_count()}
    R = []
    for j in range(w - 1):
        L = P if j == 0 else M[f"T{j}"]
        R.append([f"r{j}_{k}" for k in range(len(L))])
        for l in range(w):
            h = branch(j, l)
            M[h] = set(R[j]) | {h.lower()}
    state = sorted(set().union(*M.values()))
    D = {x: {} for x in state}
    O = {x: int(x in P or x in Z or x.startswith("t")) for x in state}
    owner = {x: tuple(sorted(h for h, F in M.items() if x in F)) for x in state}

    def add(x, a, y):
        need(x in D and y in D and a not in D[x], "transition")
        D[x][a] = y

    for j, L in enumerate(R):
        for l in range(w):
            h = branch(j, l)
            add(root, "get" + h, h.lower())
            for k, x in enumerate(L):
                add(root, f"go{j}_{l}_{k}", x)
        A = sorted(P if j == 0 else M[f"T{j}"])
        for x, y in zip(L, A, strict=True):
            add(x, f"bulk{j}", y)
    for x, y in zip(R[0], sorted(Q)):
        add(x, "wholeQ", y)
    add(root, "mark", f"t{w-1}")
    for v in V:
        a = f"a{v}"
        b = f"b{v}"
        d = f"d{v}"
        # Vertex row. The first target and all input domains are fixed.
        add(R[0][0], a, f"x{v}")
        for k, g in enumerate(U):
            if g >> v & 1:
                add(R[0][k + 1], a, f"x{v}" if off(g, v, B) else f"e{g}")
        add(R[0][0], f"c{v}", f"y{v}")
        for x in Q:
            add(x, d, f"x{v}" if x == f"y{v}" else "x*")
        for x in P:
            if not x.startswith("e"):
                add(x, b, f"z{v}" if x == f"x{v}" else t)
    for x in D:
        add(x, "back", root)
    if diagnose:
        for i, I in enumerate(sorted(set(owner.values()))):
            for x, J in owner.items():
                if J == I or set(I).isdisjoint(J):
                    add(x, "read" + str(i), t if I == J else root)
    return dict(
        spec=S, root=root, target=Uid, blocks={h: sorted(f) for h, f in M.items()}, output=O, edges=D
    )


def rows(D, F):
    dest = defaultdict(set)
    for x in F:
        for a, y in D[x].items():
            dest[a].add(y)
    return {a: frozenset(G) for a, G in dest.items()}


def reach(D, start):
    q = [start]
    seen = {start}
    for x in q:
        for y in D[x].values():
            if y not in seen:
                q.append(y)
                seen.add(y)
    return seen


def classof(h):
    return "S" if h == "S" else 0 if h in ("P", "Q") else int(h[1:].split("_")[0])


def purebad(h, g):
    if "S" in (h, g) or h == g:
        return False
    return classof(h) != classof(g) or (h.startswith("H") and g.startswith("H"))


def validate(task, all_pairs=True):
    S = task["spec"]
    D = task["edges"]
    B = {k: set(v) for k, v in task["blocks"].items()}
    w = S["w"]
    n = S["n"]
    U = task["target"]
    O = task["output"]
    root = task["root"]
    need(len(B) == w * w + 3 and set(D) == set(O) == set().union(*B.values()), "number of blocks")
    need(reach(D, root) == set(D) and all(f.get("back") == root for f in D.values()), "connectivity")
    owner = {x: frozenset(k for k, F in B.items() if x in F) for x in D}
    need(
        all(frozenset([k]) in owner.values() for k in B) and max(map(len, owner.values())) == w,
        "packing",
    )
    for k, F in B.items():
        need(len(set(O[x] for x in F)) == 1, "outputs")
        for a, G in rows(D, F).items():
            need(set.intersection(*(set(owner[y]) for y in G)), "closed supports")
    L = set(owner.values())
    # Helly: every clique of owner types has a common block.
    missing = [p for p in L if len(p) > 1]

    def helly(active, pool):
        for i, p in enumerate(pool):
            need(active & p, "compatibility")
            helly(active & p, [q for q in pool[i + 1 :] if q & p])

    helly(set(B), missing)
    if all_pairs:
        for x, y in combinations(D, 2):
            if owner[x] & owner[y]:
                continue
            need(
                O[x] != O[y] or any(O[D[x][a]] != O[D[y][a]] for a in D[x].keys() & D[y].keys()), "probe"
            )

    # Test the landing restrictions directly, including the reset.
    def inc(y):
        return [(x, a) for x in D for a, z in D[x].items() if y == z]

    R = {x for x in D if x.startswith("r0_")}
    for i in range(n):
        x = f"x{i}"
        z = f"z{i}"
        y = f"y{i}"
        b = f"b{i}"
        need(len(owner[z]) == w and owner[x] == {"P"} and owner[y] == {"Q"}, "degree")
        need(rows(D, R)[f"a{i}"] == demand(S, i), "row image")
        need(
            {a for l, a in inc(x)} == {"bulk0", f"a{i}", f"d{i}"}
            and all(len(owner[l]) == w or l == y for l, a in inc(x)),
            "x landing",
        )
        need(
            set(inc(z))
            == {(x, b)}
            | {
                (l, a)
                for l, a in inc(z)
                if a.startswith("bulk") and len(owner[l]) == w and int(a[4:]) > 0
            },
            "z landing",
        )
        need(all(D[p][f"d{i}"] == (x if p == y else "x*") for p in B["Q"]), "filter")
    for g in S["slots"]:
        need(w - len(owner[f"e{g}"]) == g.bit_count() - 1, "load")
    return dict(
        states=len(D),
        rows=sum(map(len, D.values())),
        inputs=len(set().union(*(p.keys() for p in D.values()))),
        h=len(B),
        width=w,
        owners=sorted(Counter(map(len, owner.values())).items()),
        fingerprint=fingerprint(task),
    )


def diff(A, B):
    for field in ("blocks", "root", "target", "output"):
        need(A[field] == B[field], field)
    d = A["edges"]
    e = B["edges"]
    need(d.keys() == e.keys() and all(d[x].keys() == e[x].keys() for x in d), "domain")
    L = sorted([x, a, y, e[x][a]] for x in d for a, y in d[x].items() if y != e[x][a])
    num = len(set(A["spec"]["active"]) ^ set(B["spec"]["active"]))
    need(len(L) == num, "switch did not cost one arc")
    return L


def graphs():
    common = parse("01 02 12 34 45")
    return tuple(specs(6, 2, uniform(6, 2), A) for A in [common, common + parse("35")])


def triples():
    common = parse("013 014 023 025 045 124 125 135 234")
    V = uniform(6, 3)
    return tuple(specs(6, 3, V, sorted(set(V) - set(common + parse(a)))) for a in ["012", "015"])
