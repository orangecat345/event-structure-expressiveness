"""Width two on two copies. Synthesize by intersections, then replay from reset."""

from pathlib import Path
import sys

LOC = Path(__file__).resolve().parent
sys.path.insert(1, str(LOC.parent / "两码与截面"))
from front import *

from directed import G, split, Pre, Term
from cycle import ALL, E, vec, flags, mixed


def point(p):
    x, y = p
    return (x, vec(y))


domain = sorted({point(x) for x in ALL})
obs = {point(x): flags(x) for x in ALL}
edges = {p: {} for p in domain}
for x in ALL:
    for a, y in E[x].items():
        u = a // 2 if a < 8 else a - 4
        p, q = point(x), point(y)
        need(edges[p].setdefault(u, q) == q, "conflict")


# Each mixed point consults a zero-output row with empty source at one and successor at two.
def fullblocks(reports=0):
    f = [{(0, r) for r in g} for g in G] + [{(i, (0,) * 4)} for i in range(1, 8)]
    for j in range(3):
        i = 3 - j
        for t in range(2):
            r = tuple(t if k == i else 2 for k in range(4))
            (b,) = [g for g in f if (0, r) in g]
            item = point(mixed(j, 1 + 2 * t))
            if reports >> j & 1:
                f.append({item})
            else:
                b.add(item)
    return [tuple(sorted(v)) for v in f]


B = fullblocks()

side = {19: 0, 20: 0, 23: 0, 31: 0, 28: 0, 21: 1, 24: 1, 25: 1, 33: 1, 29: 1}
cross = (31, 33)
end = (19, 21, 28, 29)


def chunks(i):
    share = {
        19: [1],
        21: [1],
        28: [0],
        29: [0],
        20: [1, 2],
        23: [2],
        24: [1, 2],
        25: [2],
        31: [0],
        33: [0],
    }
    return tuple(tuple(z for n, z in enumerate(B[i]) if (n in share[i]) == b) for b in [True, False])


def grid(shift=0, force_elbows=False, reports=(0, 0)):
    X, Y = map(fullblocks, reports)
    for i, j in product(range(len(X)), range(len(Y))):
        g, h = X[i], Y[j]
        if i not in side or j not in side or side[i] ^ side[j] == shift:
            yield (i, j, "full"), frozenset(product(g, h))
            continue
        a, b = chunks(i)
        c, d = chunks(j)
        if i not in end:
            yield (i, j, "row0"), frozenset(product(a, h))
        if j not in end:
            yield (i, j, "col0"), frozenset(product(g, c))
        x, y = frozenset(product(b, h)), frozenset(product(g, d))
        if force_elbows or i not in cross and j not in cross:
            yield (i, j, "L"), x | y
        else:
            yield (i, j, "row1"), x
            yield (i, j, "col1"), y


def controller(grid, reports=None):
    table = dict(grid)
    labels = defaultdict(set)
    delta = {}
    out = {}
    bad = []
    for k, sup in table.items():
        o = {
            tuple(obs[a] if reports is None else (*obs[a], reports[i] & a[0]) for i, a in enumerate(p))
            for p in sup
        }
        need(len(o) == 1, "output")
        out[k] = o.pop()
        for p in sup:
            labels[p].add(k)
    for k, sup in table.items():
        D = defaultdict(set)
        for p in sup:
            for j, x in enumerate(p):
                for a, y in edges[x].items():
                    D[j, a].add(p[:j] + (y,) + p[j + 1 :])
        for a, V in D.items():
            possible = set.intersection(*(labels[z] for z in V))
            if not possible:
                bad.append((k, a, sorted(V), [sorted(labels[z]) for z in sorted(V)]))
            else:
                delta[k, a] = min(possible)
    return labels, delta, out, bad


from cycle import START


def replay(shift, fold):
    L, D, U, b = controller(grid(shift))
    need(not b, "closure")
    z = point(START) if fold else START
    S = (point(START),) * 2
    (k,) = L[S]
    todo = [((z, z), k)]
    seen = set(todo)
    got = defaultdict(set)
    n = 0
    idx = edges if fold else E

    def shr(p):
        return p if fold else tuple(map(point, p))

    for cuts, s in todo:
        mask = shr(cuts)
        need(s in L[mask] and U[s] == tuple(obs[v] for v in mask), "wrong observation")
        got[cuts].add(s)
        for i, x in enumerate(cuts):
            for a, y in idx[x].items():
                u = a if fold else (a // 2 if a < 8 else a - 4)
                t = D[s, (i, u)]
                v = cuts[:i] + (y,) + cuts[i + 1 :]
                e = (v, t)
                if e not in seen:
                    todo.append(e)
                    seen.add(e)
                n += 1
    need(
        len({s for _, s in todo}) == len(U) == 2578 and len(got) == (94 if fold else 272) ** 2,
        "unreachable code or cut",
    )
    need(all(got[x] == L[shr(x)] for x in got), "missing witnesses")
    need(max(map(len, got.values())) == 2, "not width two")
    need((len(todo), n) == ((9358, 48316) if fold else (79952, 625456)), "replay counts")
    return dict(
        shift=shift,
        fold=fold,
        codes=len({s for _, s in todo}),
        cuts=len(got),
        pairs=len(todo),
        edges=n,
        counts=dict(Counter(map(len, got.values()))),
        complete_images=sum(got[x] == L[shr(x)] for x in got),
    )


def priced(J, K):
    return (50 + 2 * J.bit_count()) * (50 + 2 * K.bit_count()) + 78


def data(shift, reports=None):
    L, D, U, b = controller(grid(shift, reports=reports or (0, 0)), reports)
    need(not b, "incomplete table")
    keys = sorted(U)
    ix = {k: i for i, k in enumerate(keys)}
    (start,) = L[(point(START),) * 2]
    return dict(
        shift=shift,
        reports=reports,
        start=ix[start],
        labels=keys,
        outputs=[U[k] for k in keys],
        actions=[(a, j) for j in range(2) for a in range(12)],
        transition=[
            [ix.get(D.get((k, (j, a // 2 if a < 8 else a - 4)))) for j in range(2) for a in range(12)]
            for k in keys
        ],
    )


def audit():
    need(len(domain) == 94 and len(B) == 50, "single domain")
    need({i for i, c in enumerate(G) if c in Pre + Term} == set(side), "changed block order")
    experiments = []
    for phase in [0, 1]:
        L, D, U, b = controller(grid(phase))
        need(
            not b and len(L) == 94**2 and len(U) == 2578 and max(map(len, L.values())) == 2,
            "width or closure",
        )
        T = data(phase)
        from hashlib import sha256

        buf = (json.dumps(T, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")
        _, _, cheap, fail = controller(grid(phase, True))
        need(len(cheap) == 2560 and fail, "negative control unexpectedly closed")
        experiments.append(
            dict(
                shift=phase,
                codes=len(U),
                rows=len(L),
                used=len(D),
                cost_by_kind=dict(Counter(k[2] for k in U)),
                bad_elbows=len(fail),
                export_sha256=sha256(buf).hexdigest(),
                export_bytes=len(buf),
            )
        )
    return dict(
        blocks={
            i: dict(
                name=name(G[i]), side=side[i], split=[name(tuple(x[1] for x in t)) for t in chunks(i)]
            )
            for i in side
        },
        upper=experiments,
    )


def named_replay(export):
    # Start with the exported, numbered table only. Use physical bit updates.
    T = json.loads(export)
    N = len(T["labels"])
    acts = {tuple(a): i for i, a in enumerate(T["actions"])}
    J = T["reports"]
    step = T["transition"]
    expected = priced(*(J or [0, 0]))
    need(N == expected and len(acts) == 24, "size")
    start = ((START, START), T["start"])
    seen = {start}
    todo = [start]
    D = defaultdict(set)
    moves = 0
    for p, t in todo:
        D[p].add(t)
        for j, x in enumerate(p):
            out = list(flags(x))
            if J is not None:
                out.append(x[0] & J[j])
            need(out == T["outputs"][t][j], "wrong external readout")
            for a, u in E[x].items():
                n = step[t][acts[a, j]]
                need(type(n) is int and 0 <= n < N, "invalid update")
                e = (p[:j] + (u,) + p[j + 1 :], n)
                if e not in seen:
                    seen.add(e)
                    todo.append(e)
                moves += 1
    need(
        len({t for p, t in todo}) == expected and len(D) == 272**2 and max(map(len, D.values())) == 2,
        "bad width or reachability",
    )
    return dict(visits=len(todo), edges=moves, width=max(map(len, D.values())), codes=expected)


def extensions():
    costs = Counter()
    for J, K in product(range(8), repeat=2):
        tag = (J, K)
        U, D, O, b = controller(grid(reports=tag), tag)
        need(
            len(O) == priced(J, K) and len(U) == 94**2 and max(map(len, U.values())) == 2 and not b,
            "mask error",
        )
        costs[len(O)] += 1
    return dict(
        masks=costs,
        named=[
            named_replay(json.dumps(data(i, j)))
            for i, j in [(0, None), (1, None), (0, (7, 7)), (1, (5, 2))]
        ],
    )


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--table", type=int, choices=[0, 1])
    cli.add_argument("--reports", type=int, choices=range(8), nargs=2)
    args = cli.parse_args()
    if args.table is not None:
        sys.stdout.buffer.write(
            (
                json.dumps(data(args.table, args.reports), sort_keys=True, separators=(",", ":")) + "\n"
            ).encode("ascii")
        )
    else:
        print(json.dumps(dict(summary=audit(), full=[replay(i, False) for i in [0, 1]]), indent=2))
