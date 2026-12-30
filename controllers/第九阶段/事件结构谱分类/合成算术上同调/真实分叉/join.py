"""Synthesize and replay integer-indexed joint controllers on the 272 physical cuts."""

from cones import *
import partners
from argparse import ArgumentParser
from hashlib import sha256
import json


def enc(x):
    return (json.dumps(x, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def named_section(s):
    merges = []
    for i in OIDS:
        if i in (30, 37):
            for a in BITS:
                merges.append({x for k in range(16) if k >> 1 & 1 == a for x in phys(G[i], k)})
        else:
            merges.append({x for f in family(i) for x in f})
    parts = close(V, s, merges)
    need(len(parts) == 51 and unsafe(parts) is None, "variable section on returns")
    F = [lit(g) for g in list(parts) + list(SEVEN)]
    for j, t in product(range(3), range(2)):
        count = tuple(t if u == 3 - j else 2 for u in range(4))
        target = next(g for g in F if any(i == 0 and vec(x) == count for i, x in g))
        target.update(y for y in ALL if y[0] == 1 << j and y[1].bit_count() == t + 1)
    return [frozenset(z) for z in F]


def visible(x, J=None):
    return flags(x) if J is None else (*flags(x), x[0] & J)


def audit(F):
    C = {x: i for i, h in enumerate(F) for x in h}
    need(
        len(F) == len(set(C.values())) and len(C) == sum(map(len, F)) and set(C) == set(ALL),
        "full partition",
    )
    Q = {}
    d = {}
    for x, k in C.items():
        need(Q.setdefault(k, flags(x)) == flags(x), "partition outputs")
        for a, y in E[x].items():
            need(d.setdefault((k, a), C[y]) == C[y], "not a correct pure section")


def parts(p):
    return [named_section(s) if p == V else partners.lift(partners.sections(s)) for s in BITS]


def facets(p):
    A, B = parts(p)
    audit(A)
    audit(B)
    O = sorted(set(A) & set(B), key=min)
    D = [[g for g in X if g not in O and not any(g < t for t in Y)] for X, Y in ((A, B), (B, A))]
    L = [[g for g in X if g not in O and any(g < t for t in Y)] for X, Y in ((A, B), (B, A))]
    U0 = O + D[0] + D[1]
    for s in BITS:
        need((len(O), len(D[s]), len(L[s])) == ((40, 5, 8) if p == U else (42, 10, 6)), "shape")
        for g in L[s]:
            need(len([a for a in D[1 - s] if g < a]) == 1, "private child")
        need(all(any(lit(g) <= a for a in D[s]) for g in seeds(p, s)), "direction mismatch")
    for k in range(16):
        chart = {x for g in G for x in phys(g, k)}
        expected = {frozenset(lit(phys(g, k))) for g in G} | {frozenset(lit(g)) for g in SEVEN}
        core = lit(chart) | set().union(*(lit(g) for g in SEVEN))
        seen = {a & core for a in U0}
        need({a for a in seen if not any(a < b for b in seen)} == expected, "changed chart")
    return O, D, L


def cells(p, q, b):
    X, A, F = facets(p)
    Y, B, T = facets(q)
    for u, v in product(X, Y + B[0] + B[1]):
        yield u, v
    for a in BITS:
        for u, v in product(A[a], Y + B[a ^ b] + T[a ^ b]):
            yield u, v
        for u, v in product(F[a], B[a ^ b]):
            yield u, v


def price(p, q, reports=None):
    h, k = [2 * u.bit_count() for u in reports or (0, 0)]
    return (50 + 12 * (p == V) + h) * (50 + 12 * (q == V) + k) + [78, 120, 40][int(p == V) + int(q == V)]


def raw(p, q, b):
    need(p in (U, V) and q in (U, V) and b in BITS, "orientation")
    if p == q == U:
        old = layout.data(b)
        return {k: old[k] for k in ("actions", "start", "outputs", "transition")}, None
    shapes = list(cells(p, q, b))
    owners = defaultdict(set)
    actions = [(a, j) for j in range(2) for a in range(12)]
    out = []
    steps = []
    for k, (X, Y) in enumerate(shapes):
        for z in product(X, Y):
            owners[z].add(k)
        out.append((flags(min(X)), flags(min(Y))))
    need(
        len(shapes) == price(p, q) and len(owners) == 272**2 and max(map(len, owners.values())) == 2,
        "width",
    )
    for k, (X, Y) in enumerate(shapes):
        step = {}
        for j, (A, B) in enumerate(((X, Y), (Y, X))):
            D = defaultdict(set)
            for v in A:
                for a, u in E[v].items():
                    D[a].add(u)
            for a, Z in D.items():
                pairs = product(B, Z) if j else product(Z, B)
                common = set.intersection(*(owners[e] for e in pairs))
                need(common, "no single numbered successor")
                step[a, j] = min(common)
        steps.append([step.get(a) for a in actions])
    (start,) = owners[START, START]
    return dict(actions=actions, start=start, outputs=out, transition=steps), owners


def run(buf, reports=None):
    J, K = reports or (None, None)
    # The only implementation input is a numbered Moore machine.
    T = json.loads(buf)
    out = T["outputs"]
    step = T["transition"]
    act = {tuple(x): i for i, x in enumerate(T["actions"])}
    need(
        len(step) == len(out) and len(act) == 24 and set(act) == set(product(range(12), BITS)),
        "bad alphabet",
    )
    todo = [(START, START, T["start"])]
    seen = set(todo)
    moves = 0
    R = defaultdict(set)
    for x, y, k in todo:
        need(out[k] == [list(visible(x, J)), list(visible(y, K))], "incorrect enables")
        R[x, y].add(k)
        for j, t in enumerate((x, y)):
            for a, u in E[t].items():
                n = step[k][act[a, j]]
                need(type(n) is int and 0 <= n < len(out), "undefined legal transition")
                z = (u, y, n) if j == 0 else (x, u, n)
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
                moves += 1
    need(
        len(R) == 272**2
        and set(k for x, y, k in todo) == set(range(len(out)))
        and max(map(len, R.values())) == 2,
        "cuts, reachable codes or width",
    )
    return R, dict(
        block_checks=inspect(R),
        cuts=len(R),
        pairs=len(todo),
        updates=moves,
        codes=len(out),
        hist=Counter(map(len, R.values())),
        export_bytes=len(buf),
        export_sha256=sha256(buf).hexdigest(),
    )


def read_forks(R):
    mate = endpoints(U)
    low = {x: next(H for (z, s), H in mate.items() if z == x and vec(min(H))[0] == 0) for x in FORKS}
    high = {x: next(H for (z, s), H in mate.items() if z == x and vec(min(H))[0] == 2) for x in FORKS}
    D = {}
    for x, y in product(FORKS, repeat=2):
        C = R[(0, x), (0, y)]
        need(len(C) == 2, "no double fork")
        for k in C:
            a = [s for s, H in enumerate((low[x], high[x])) if all(k in R[(0, u), (0, y)] for u in H)]
            b = [s for s, H in enumerate((low[y], high[y])) if all(k in R[(0, x), (0, u)] for u in H)]
            need(
                len(a) == len(b) == 1 and D.setdefault((x, y), a[0] ^ b[0]) == a[0] ^ b[0],
                "wrong witness pair",
            )
    return tuple("".join(str(D[x, y]) for y in sorted(FORKS)) for x in sorted(FORKS))


def inspect(R):
    required = {tuple(sorted(lit(phys(g, k)))) for k in range(16) for g in G}
    required.update(tuple(lit(g)) for g in SEVEN)
    for g in required:
        for y in ALL:
            need(
                set.intersection(*(R[x, y] for x in g)) and set.intersection(*(R[y, x] for x in g)),
                "lost common code",
            )
    return len(required) * len(ALL) * 2


def lift(T, names, reports):
    # Combine old integer state with the actually reachable reported masks.
    # Mask update can be computed without inspecting the physical cut.
    J, K = reports
    need(all(type(i) is int and 0 <= i <= 7 for i in reports), "bad masks")
    labels = sorted({(s, a & J, b & K) for s, a, b in names})
    index = {x: i for i, x in enumerate(labels)}
    out = []
    steps = []
    for s, u, v in labels:
        (x, y) = T["outputs"][s]
        out.append(((*x, u), (*y, v)))
        step = []
        for (a, j), t in zip(T["actions"], T["transition"][s]):
            next_regs = [u, v]
            if 8 <= a < 11:
                next_regs[j] |= reports[j] & (1 << (a - 8))
            if a == 11:
                next_regs[j] = 0
            step.append(index.get((t, *next_regs)))
        steps.append(step)
    return (
        dict(actions=T["actions"], start=index[T["start"], 0, 0], outputs=out, transition=steps),
        labels,
    )


def reachable_regs(R):
    return sorted({(s, x[0], y[0]) for (x, y), Q in R.items() for s in Q})


def report_batch(p, q, b, base, names):
    full, idx = lift(base, names, (7, 7))
    R, tot = run(enc(full), (7, 7))
    need(
        {(s, x[0], y[0]) for (x, y), Q in R.items() for s in Q}
        == {(s, u, v) for s, (_, u, v) in enumerate(idx)},
        "lifted register assignment",
    )
    check(R, tot, None, p, q, b, (7, 7))
    need(tot["codes"] == price(p, q, (7, 7)) and tot["block_checks"] == 188768, "full report shape")
    res = []
    for J, K in product(range(8), repeat=2):
        bits = (J, K)
        T, labels = lift(base, names, bits)
        pos = {g: i for i, g in enumerate(labels)}
        proj = [pos[s, u & J, v & K] for s, u, v in idx]
        need(
            proj[full["start"]] == T["start"] and len(set(proj)) == len(labels) == price(p, q, bits),
            "projection",
        )
        for s, t in enumerate(proj):
            (a, bx) = full["outputs"][s]
            need(T["outputs"][t] == ((*a[:2], a[2] & J), (*bx[:2], bx[2] & K)), "projected observer")
            for j, v in enumerate(full["transition"][s]):
                if v is not None:
                    need(T["transition"][t][j] == proj[v], "projected transition")
        res.append([J, K, len(labels), sha256(enc(T)).hexdigest()])
    return dict(fixed=tot, all_masks=res)


def make(p, q, b, reports=None):
    T, owners = raw(p, q, b)
    if reports is None:
        return T, owners
    if owners is None:
        owners = run(enc(T))[0]
    Q, labels = lift(T, reachable_regs(owners), reports)
    return Q, None


def batch(p, q, b):
    T, owners = raw(p, q, b)
    R, base = run(enc(T))
    check(R, base, owners, p, q, b, None)
    names = reachable_regs(R)
    res = report_batch(p, q, b, T, names)
    need(
        res["fixed"]["pairs"] == base["pairs"] and res["fixed"]["updates"] == base["updates"],
        "lift changed traces",
    )
    res.update(original=base)
    return res


def check(R, res, ref, p, q, b, reports):
    need(ref is None or ref == R, "reachable support differs from proposal")
    actual = read_forks(R)
    L = signed_modes()
    i = (int(p == V) * 2 + int(q == V)) * 2 + b
    need(actual == L["modes"][i]["edges"], "failure to preserve named parity")
    need(res["codes"] == price(p, q, reports), "price")
    res.update(left=p, right=q, offset=b, reports=reports, actual=actual)
    return res


def replay(p, q, b, reports=None):
    T, ref = make(p, q, b, reports)
    R, res = run(enc(T), reports)
    return check(R, res, ref, p, q, b, reports)


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("left", choices=("uniform", "named"))
    a.add_argument("right", choices=("uniform", "named"))
    a.add_argument("--offset", type=int, choices=BITS, default=0)
    a.add_argument("--reports", type=int, nargs=2, choices=range(8), metavar=("J", "K"))
    a.add_argument("--table", action="store_true")
    args = a.parse_args()
    p, q = (V if t == "named" else U for t in (args.left, args.right))
    if args.table:
        sys.stdout.buffer.write(enc(make(p, q, args.offset, args.reports)[0]))
    else:
        print(json.dumps(replay(p, q, args.offset, args.reports), indent=2))
