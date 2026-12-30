"""The induced graph and the behavior inherited from the full interface differ.
Enumerate physical pairs, and replay both small machines and the 53 by 53 witness.
"""

from palette import *
from cycle import flags, Core, incompatible
from collections import deque

G = {x: {a: y for a, y in E[x].items() if not all(y)} for x in ALL if not all(x)}


def suffix(graph, observe):
    # Ordered pairs would be redundant. Use the smallest common-action closed test.
    R = {tuple(sorted((x, y))) for x, y in combinations(graph, 2) if observe(x) != observe(y)}
    while True:
        add = set()
        for x, y in combinations(graph, 2):
            if tuple(sorted((x, y))) in R:
                continue
            if any(
                tuple(sorted((graph[x][a], graph[y][a]))) in R for a in graph[x].keys() & graph[y].keys()
            ):
                add.add(tuple(sorted((x, y))))
        if not add:
            return R
        R |= add


def split():
    all_pairs = set(combinations(sorted(G), 2))
    require = {edge for edge in all_pairs if incompatible(*edge, 0)}
    full = suffix(E, flags) & all_pairs
    marked = suffix(G, lambda x: flags(x) + (int(not x[1]),))
    weak = suffix(G, flags)
    need(full == require == marked and weak < full, "not the same separation")
    gap = sorted(full - weak)
    need(len(gap) == 9, "unexpected lost tests")
    for x, y in gap:
        need(
            x[0] == 0
            and y[0].bit_count() == 2
            and flags(x) == flags(y)
            and not (G[x].keys() & G[y].keys()),
            "lost witness",
        )
        a = next(iter(G[y]))
        need(flags(E[x][a]) != flags(E[y][a]), "missing one-step probe")
    return dict(pairs=len(all_pairs), inherited=len(full), weakened=len(weak), lost=gap)


def single(pure):
    if pure:
        parts = [{p for p in h if p in G} for h in source(True)[0]]
        blocks = [h for h in parts if h]
        S = {x: {i} for i, h in enumerate(blocks) for x in h}
    else:
        S = {x: set(v) for x, v in Core().S.items()}
    need(set(G) == set(S), "domain")
    for m in [3, 5, 6]:
        S[m, 0] = {min(q for x in S if x[0] == 0 and flags(x) == flags((m, 0)) for q in S[x])}
    Q = set().union(*S.values())
    need(len(Q) == (49 if pure else 47), "fold")
    D = {}
    O = {}
    for q in Q:
        pts = [x for x in G if q in S[x]]
        obs = {flags(x) for x in pts}
        need(len(obs) == 1, "different observations")
        O[q] = obs.pop()
        for a in range(12):
            v = [S[G[x][a]] for x in pts if a in G[x]]
            if not v:
                continue
            D[q, a] = min(set.intersection(*v))
    seen = {(START, next(iter(S[START])))}
    todo = list(seen)
    while todo:
        x, q = todo.pop()
        need(flags(x) == O[q], "readout")
        for a, y in G[x].items():
            r = D[q, a]
            need(r in S[y], "wrong code")
            if (y, r) not in seen:
                seen.add((y, r))
                todo.append((y, r))
    need(len(seen) == sum(map(len, S.values())), "reachability")
    return dict(codes=len(Q), uses=len(seen), width=max(map(len, S.values())), arrows=len(D))


def witness(physical=True):
    A, c, V, D, O, I = source(False)
    H, F, trail = relation(D, [O[i] for i in range(len(A))])
    heads = [c] + [I[m, 0] for m in [3, 5, 6]]
    leaves = {i: sorted(j for j in range(53) if tuple(sorted((i, j))) in F) for i in heads}
    need(H == F and sorted(map(len, leaves.values())) == [1, 2, 2, 2], "component size")
    need(len(set(heads).union(*map(set, leaves.values()))) == 11, "star overlap")
    labels = {(i, j): (i, j) for i, j in product(range(53), repeat=2)}
    for a, b in product(heads, repeat=2):
        labels[a, b] = labels[leaves[a][0], leaves[b][0]]
        for i, j in zip(leaves[a], leaves[b]):
            labels[a, j] = labels[i, b]
    codes = set(labels.values())
    need(
        len(codes) == 2768
        and all(
            len({labels[x, y] for x in range(53)}) == len({labels[y, x] for x in range(53)}) == 53
            for y in range(53)
        ),
        "projection size",
    )
    M = {}
    out = {}
    for (i, j), q in labels.items():
        need(out.setdefault(q, (O[i], O[j])) == (O[i], O[j]), "outputs")
        for k, u in enumerate((i, j)):
            for a, v in D[u].items():
                z = labels[v, j] if k == 0 else labels[i, v]
                need(M.setdefault((q, k, a), z) == z, "ambiguous successor")
    count = 0
    if physical:
        join = lambda x, y: labels[I[x], I[y]]
        init = (START, START)
        seen = {init: join(*init)}
        todo = [init]
        while todo:
            x, y = todo.pop()
            q = seen[x, y]
            need(out[q] == (flags(x), flags(y)), "bad observation")
            for k, u in enumerate((x, y)):
                for act, v in G[u].items():
                    w = (v, y) if k == 0 else (x, v)
                    if w not in seen:
                        todo.append(w)
                    need(
                        seen.setdefault(w, M[q, k, act]) == M[q, k, act] == join(*w), "wrong simulation"
                    )
                    count += 1
        need(len(seen) == 263**2 and set(seen.values()) == codes, "not reachable")
    return dict(labels=len(codes), legal_updates=count, stars=leaves, pruning=trail)


def test():
    return dict(checks=split(), single=[single(b) for b in (False, True)], example=witness())


if __name__ == "__main__":
    print(test())
