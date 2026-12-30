"""Exact two-factor pure prices conditional on 53 labels in each factor."""

from planes import *

COUNT53 = """0011/2200 0012/2201 0021/2210 0101/1020 0102/1021 0110/1000
0111/1001 0112/1002 0120/1010 0121/1011 0122/1012 0201/1120/2010
0202/1121/2011 0210/1100 0211/1101/2020 0212/1102/2021 0220/1110/2000
0221/1111/2001 0222/1112/2002 1122/2012 1201/2120 1202/2121 1210/2100
1211/2101 1212/2102 1220/2110 1221/2111 1222/2112"""


def source(full):
    if full:
        v = (2, 48)
        H = [set(b) - {v} for b in t.lift(t.middle(0))] + [{v}]
        center = 52
    else:
        C = [t.parse(b) for b in COUNT53.split()]
        C = sorted(C + [(x,) for x in t.V if all(x not in h for h in C)])
        H = [{x for x in b if not x[0] or not x[1]} for b in t.lift(C)]
        center = next(i for i, h in enumerate(H) if (0, 240) in h)
    need(len(H) == 53 and all(H), "label count")
    pts = {x for x in ALL if full or not x[0] or not x[1]}
    ids = {x: i for i, h in enumerate(H) for x in h}
    need(set(ids) == pts and sum(map(len, H)) == len(pts), "not a partition")
    delta = [{} for _ in H]
    obs = {}
    for x, i in ids.items():
        need(obs.setdefault(i, flags(x)) == flags(x), "readout")
        for u, y in E[x].items():
            if y in pts:
                need(delta[i].setdefault(u, ids[y]) == ids[y], "update")
    leaves = [i for i in range(53) if obs[i] == obs[center] and not set(delta[i]) & set(delta[center])]
    need(len(leaves) == (7 if full else 1), "wrong degree")
    return H, center, leaves, delta, obs, ids


def two(full, replay=True):
    H, u, V, d, O, ids = source(full)
    # Equal diagonals over a chosen leaf and crossed pairs for every leaf.
    cells = {(i, j): (i, j) for i, j in product(range(53), repeat=2)}
    for j in V:
        cells[u, j] = cells[j, u]
    cells[u, u] = cells[V[0], V[0]]
    reach = set(cells.values())
    need(len(reach) == (2801 if full else 2807), "price")
    for i in range(53):
        need(len({cells[i, j] for j in range(53)}) == 53, "column collapse")
        need(len({cells[j, i] for j in range(53)}) == 53, "row collapse")
    out = {}
    moves = {}
    for (i, j), l in cells.items():
        need(out.setdefault(l, (O[i], O[j])) == (O[i], O[j]), "output")
        for a0, v in d[i].items():
            need(moves.setdefault((l, 0, a0), cells[v, j]) == cells[v, j], "first move")
        for a0, v in d[j].items():
            need(moves.setdefault((l, 1, a0), cells[i, v]) == cells[i, v], "second move")
    size = 0
    if replay:
        initial = (0, 0)
        join = lambda x, y: cells[ids[x], ids[y]]
        who = {(initial, initial): join(initial, initial)}
        todo = list(who)
        while todo:
            x, y = todo.pop()
            m = who[x, y]
            need(out[m] == (flags(x), flags(y)), "wrong enable")
            for k, w in enumerate((x, y)):
                for act, v in E[w].items():
                    if v not in ids:
                        continue
                    nxt = (x, v) if k else (v, y)
                    q = moves[m, k, act]
                    if nxt not in who:
                        todo.append(nxt)
                    need(who.setdefault(nxt, q) == q == join(*nxt), "history leaked")
                    size += 1
        need(len(who) == len(ids) ** 2 and set(who.values()) == reach, "missing cut or label")
    return dict(
        full=full,
        labels=len(H),
        center=u,
        leaves=V,
        codes=len(reach),
        transitions=len(moves),
        physical_cuts=len(ids) ** 2,
        legal_updates=size,
        center_points=sorted(H[u]),
    )


if __name__ == "__main__":
    for b in [False, True]:
        print(two(b))
