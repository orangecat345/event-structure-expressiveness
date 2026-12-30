"""Produce controllers, including all physical and environmental rows.
Prices are for reachable codes, not for combinational delay."""

from layered import cells, need, demand, branch, rows, make, graphs, triples, validate
from cost import checked, norm


def environment(r, shape="cycle"):
    need(r > 0, "environment")
    if shape == "quiet":
        need(r == 1, "quiet needs a single layer")
        return [{}]
    if shape == "cycle":
        return [{"@step": (i + 1) % r} for i in range(r)]
    if shape == "star":
        return [{f"@to{k}": k for k in range(r)}] + [{"@home": 0} for i in range(r - 1)]
    if shape == "line":
        return [
            dict(
                {"@idle": i},
                **({"@prev": i - 1} if i else {}),
                **({"@next": i + 1} if i + 1 < r else {}),
            )
            for i in range(r)
        ]
    raise ValueError("unknown shape")


def tree(env):
    order = [0]
    seen = {0}
    for x in order:
        for a, y in sorted(env[x].items()):
            need(a.startswith("@") and 0 <= y < len(env), "environment name or endpoint")
            if y not in seen:
                order.append(y)
                seen.add(y)
    need(len(order) == len(env), "not reachable")
    U = {0}
    while True:
        T = U | {i for i, d in enumerate(env) if set(d.values()) & U}
        if U == T:
            break
        U = T
    need(len(U) == len(env), "not strongly connected")
    return order


def mainrow(a):
    if a == "back" or a.startswith("read"):
        return None
    if a.startswith("go"):
        j, l, _ = map(int, a[2:].split("_"))
        return branch(j, l)
    if a.startswith("get"):
        return a[3:]
    return None


def program(task, env, opt):
    S = task["spec"]
    M = task["blocks"]
    D = task["edges"]
    n = S["n"]
    r = len(env)
    O = tree(env)
    B = norm(n, r, opt["loads"])
    A = opt["faces"]
    target = task["target"]
    need(opt["layers"] == r and len(A) == r, "allocation length")
    V = range(n)
    h = branch(0, 0)
    loose = set(V) - set(cells(opt["selected"]))

    def xid(i):
        return f"X{i}"

    def yid(i):
        return f"Y{i}"

    def cname(l, b):
        return f"{l}/{b}"

    claim = [dict(M) for _ in env]
    owner = dict(zip(M, M))
    for i in V:
        u = xid(i)
        owner[u] = "P"
        if i not in loose:
            for l, s in enumerate(A):
                if s >> i & 1:
                    claim[l][u] = sorted(demand(S, i))
        else:
            owner[yid(i)] = "Q"
            claim[0][yid(i)] = [f"y{i}"]
            for l in O[: B[i]]:
                claim[l][u] = [f"x{i}"]
    cover = {k: set(v) for k, v in M.items()}
    data = {}
    for l, F in enumerate(claim):
        for k, G in F.items():
            f = rows(D, G)

            def choose(a, T):
                if k == h:
                    if a.startswith("a"):
                        i = int(a[1:])
                        if A[l] >> i & 1:
                            return xid(i)
                    if a.startswith("c") and l == 0:
                        i = int(a[1:])
                        if i in loose:
                            return yid(i)
                if k.startswith("Y") and a == f"d{k[1:]}":
                    return "X" + k[1:]
                if k.startswith("X") and a == f"b{k[1:]}":
                    return target
                if a.startswith("b") and a != "back" and not a.startswith("bulk"):
                    return "T0"
                u = mainrow(a)
                if u is not None:
                    return u
                return next(b for b, R in cover.items() if T <= R)

            Frow = {}
            for a, T in sorted(f.items()):
                b = choose(a, T)
                need(b in F and T <= set(F[b]), ("not closed", k, l, a, b, T))
                Frow[a] = cname(l, b)
            for a, m in env[l].items():
                b = owner[k]
                if k.startswith("X") and int(k[1:]) in loose and k in claim[m]:
                    b = k
                Frow[a] = cname(m, b)
            data[cname(l, k)] = dict(layer=l, support=G, bit=task["output"][G[0]], step=Frow)
    need(len(data) == opt["codes"], "code count")
    return dict(task=task, environment=env, reset=cname(0, "S"), codes=data, opt=opt)


def free(task):
    # Releasing all prescribed co-coding requirements. A pure h-state partition.
    S = task["spec"]
    D = task["edges"]
    F = {}
    w = S["w"]
    for x in D:
        if x == "s":
            u = "S"
        elif x[0] == "r":
            j = int(x[1:].split("_")[0])
            l = 0
            if j:
                z = D[x][f"bulk{j}"]
                l = 0 if z.startswith("z") else 1 if z.startswith("t") else 2
                need(l < w, "not enough source blocks")
            u = branch(j, l)
        elif x[0] == "h":
            u = x.upper()
        elif x[0] == "t":
            u = "T" + x[1:]
        elif x[0] == "z":
            u = "T0"
        elif x[0] == "y":
            u = "Q"
        else:
            u = "P"
        need(x in task["blocks"][u], "not a refinement")
        F.setdefault(u, []).append(x)
    need(len(F) == len(task["blocks"]), "packing")
    code = {x: u for u, Y in F.items() for x in Y}
    for u, A in F.items():
        for T in rows(D, A).values():
            need(len({code[x] for x in T}) == 1, "free partition")
    return F


def demo(S, r=1, b=1, shape="cycle"):
    G = make(S)
    V = validate(G)
    opt = checked(S, r, b)
    return program(G, environment(r, shape), opt)


if __name__ == "__main__":
    from argparse import ArgumentParser
    import json
    from audit import audit

    p = ArgumentParser(description=__doc__)
    p.add_argument("--case", choices=["path", "closed", "A", "B"], default="path")
    p.add_argument("--layers", type=int, default=1)
    p.add_argument("--shape", choices=["quiet", "cycle", "line", "star"], default="cycle")
    p.add_argument("--loads", type=int, nargs="+", default=[1])
    p.add_argument("--table", action="store_true")
    a = p.parse_args()
    b = a.loads if len(a.loads) > 1 else a.loads[0]
    S = dict(zip(["path", "closed", "A", "B"], graphs() + triples()))[a.case]
    T = demo(S, a.layers, b, a.shape)
    W = audit(T)
    print(json.dumps(T if a.table else dict(plan=T["opt"], replay=W), sort_keys=True))
