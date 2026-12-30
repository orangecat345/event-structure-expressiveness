"""Quota-optimal tables and pure covers for the prime factor."""

from itertools import combinations
from layered import need, rows, cells, fingerprint, triples
from diamonds import plant, audit_map, bitpair
from program import tree, environment
from pure import Closure
from cost import checked, norm
from audit import audit


def premium(T, env, opt):
    S = T["spec"]
    D = T["edges"]
    M = T["blocks"]
    n = S["n"]
    V = range(n)
    r = len(env)
    order = tree(env)
    B = norm(n, r, opt["loads"])
    C = opt["faces"]
    loose = set(V) - set(cells(opt["selected"]))
    Q = [dict(M) for l in env]
    project = {k: k for k in M}
    W = {k: set(A) for k, A in M.items()}
    H = rows(D, M["H0"])
    for i in V:
        project[f"X{i}"] = "P"
        if i not in loose:
            for l, s in enumerate(C):
                if s >> i & 1:
                    Q[l][f"X{i}"] = sorted(H[f"a{i}"])
        else:
            project[f"Y{i}"] = "Q"
            Q[0][f"Y{i}"] = [f"y{i}"]
            for l in order[: B[i]]:
                Q[l][f"X{i}"] = [f"x{i}"]

    def choose(l, k, a, A):
        # Match by output probes first. The diagnostic leaves have
        # disjoint names, so the projection of each row is forced.
        if a.startswith(("ask", "bit")) or a == "done":
            return "stop" if T["output"][next(iter(A))] else "test"
        if a.startswith("flip"):
            return "F" + k[1:]
        if a.startswith("run"):
            return k if k.startswith("F") else "H" + a.split("_")[1]
        if k.startswith("F"):
            if a.startswith("d"):
                return "H" + k[1:]
            if a.startswith("a"):
                v = int(a[1:])
                if k == "F0" and v in loose and l == 0:
                    return f"Y{v}"
                return "Q"
        if k.startswith("H") and a.startswith("a"):
            v = int(a[1:])
            return f"X{v}" if k == "H0" and C[l] >> v & 1 else "P"
        if k.startswith("Y") and a == f"d{k[1:]}":
            return "X" + k[1:]
        if a.startswith("b") and a[1:].isdigit():
            return "U" if k.startswith("X") and k[1:] == a[1:] else "T"
        if a == "left" and k == "H1":
            return "U"
        if k.startswith("W"):
            return "D" + a[5:] if a.startswith("pad0_") else "P"
        return next(b for b, L in W.items() if A <= L)

    data = {}
    for l, F in enumerate(Q):
        for k, G in F.items():
            table = {}
            for a, A in sorted(rows(D, G).items()):
                z = choose(l, k, a, A)
                need(z in F and A <= set(F[z]), ("wrong target", k, a, z, A))
                table[a] = f"{l}/{z}"
            for a, m in env[l].items():
                z = project[k]
                if k.startswith("X") and int(k[1:]) in loose and k in Q[m]:
                    z = k
                table[a] = f"{m}/{z}"
            data[f"{l}/{k}"] = dict(layer=l, support=G, bit=T["output"][G[0]], step=table)
    plan = dict(opt)
    plan["codes"] = len(M) * r + sum(B) + len(loose)
    plan["bits"] = (plan["codes"] - 1).bit_length()
    need(len(data) == plan["codes"], "allocation")
    return dict(task=T, environment=env, reset="0/S", codes=data, opt=plan)


def typepair(x, y):
    if x == y:
        return False
    if any(x.startswith(a) and y.startswith(a) for a in ("F", "H", "D")):
        return True
    for a, b in [(x, y), (y, x)]:
        if a == "U" and (b in ("P", "Q", "T") or b.startswith("H")):
            return True
        if a.startswith("D") and b in ("H0", "P"):
            return True
    return False


def pure(T):
    B = T["blocks"]
    w = T["spec"]["w"]
    names = sorted(B)
    P = Closure(T)
    core = [x for x in names if x.startswith(("F", "H", "D")) or x in ("P", "Q", "T", "U")]
    neutral = sorted(set(names) - set(core))
    nonfaces = []
    for x, y in combinations(core, 2):
        if typepair(x, y):
            need(not P.check([x, y]), ("failure missed", x, y))
            nonfaces.append([x, y])
    # Enumerate maximal candidates by repeatedly deleting a conflicting
    # endpoint. No assumption on ternary or higher conditions.
    U = {frozenset(core)}
    for x, y in nonfaces:
        J = set()
        for a in U:
            if x in a and y in a:
                J.add(a - {x})
                J.add(a - {y})
            else:
                J.add(a)
        U = {a for a in J if not any(a < b for b in J)}
    L = sorted(sorted(a) + neutral for a in U)
    for A in L:
        need(P.check(A), ("unexplained failure", A))
    clique = ["U"] + [f"H{j}" for j in range(w)]
    color = [["U"], neutral + ["H0", "F0", "P", "Q", "T"]]
    for j in range(1, w):
        color.append([f"H{j}", f"F{j}"] + ([f"D{j}"] if f"D{j}" in B else []))
    need(
        all(typepair(x, y) for x, y in combinations(clique, 2))
        and all(P.check(t) for t in color)
        and sorted(sum(color, [])) == names,
        "directions",
    )
    return dict(
        zeros=len(neutral),
        forbidden=nonfaces,
        facets=len(L),
        all_sha256=fingerprint(L),
        clique=clique,
        coloring=len(color),
        witness=fingerprint(color),
    )


def demo(S, r, b=1, shape="cycle"):
    G, T, I = plant(S)
    f = G.validate()
    D = audit_map(G, T)
    P = pure(T)
    opt = checked(S, r, b)
    J = premium(T, environment(r, shape), opt)
    v = audit(J)
    return dict(**f, profile=D, source=I, directions=P, observed=v, price=J["opt"]), J, G


if __name__ == "__main__":
    import json
    from argparse import ArgumentParser

    p = ArgumentParser(description=__doc__)
    p.add_argument("--case", choices=["path", "closed", "A", "B"], default="path")
    p.add_argument("--layers", type=int, default=1)
    p.add_argument("--shape", choices=["quiet", "cycle", "line", "star"], default="cycle")
    p.add_argument("--loads", type=int, nargs="+", default=[1])
    f = p.add_mutually_exclusive_group()
    f.add_argument("--table", action="store_true")
    f.add_argument("--events", action="store_true")
    a = p.parse_args()
    b = a.loads if len(a.loads) > 1 else a.loads[0]
    S = dict(zip(["path", "closed", "A", "B"], bitpair() + triples()))[a.case]
    V, J, G = demo(S, a.layers, b, a.shape)
    print(json.dumps(G.source() if a.events else J if a.table else V, sort_keys=True))
