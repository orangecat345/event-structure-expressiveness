"""Construct the claimed palettes on the physical named cycles, with no solver."""

from pathlib import Path
from functools import lru_cache
from itertools import product, combinations
from collections import Counter
from price import size, degree, need
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(1, str(HERE.parent / "三份两码"))
from pure import source
from cycle import ALL, E, report, mixed, START


def move_mask(p, i):
    # Exchange registration 1 and i, including the two corresponding return groups.
    x, y = p
    s = list(range(3))
    s[i], s[1] = s[1], s[i]
    return (
        sum((x >> j & 1) << s[j] for j in range(3)),
        (y & 3) + sum((y >> (2 * (3 - j)) & 3) << (2 * (3 - s[j])) for j in range(3)),
    )


def blocks(mask, base):
    if base:
        need(mask == 0, "no extra reports on the base domain here")
        return source(False)[0]
    B = source(True)[0]
    if mask == 7:
        # Use a split count table on the unregistered states. A uniform predecessor
        # would force the two one-item mixed points of the same type to agree.
        A = list(source(False)[0])
    else:
        i = next(i for i in (1, 0, 2) if not (mask >> i & 1))
        A = [{move_mask(p, i) for p in h if not move_mask(p, i)[0] & mask or not p[1]} for h in B]
    for j in range(3):
        if mask >> j & 1:
            A.append({mixed(j, 1), mixed(j, 2)})
            A.append({mixed(j, 3)})
    return A


def relation(D, O):
    # Greatest candidate collision relation on distinct projected labels.
    def edge(i, j):
        return tuple(sorted((i, j)))

    G = {(i, j) for i, j in combinations(range(len(D)), 2) if O[i] == O[j]}
    init = len(G)
    profile = []
    while True:
        H = {(i, j) for i, j in G if all(edge(D[i][a], D[j][a]) in G for a in D[i].keys() & D[j].keys())}
        profile.append(len(H))
        if H == G:
            break
        G = H
    free = {(i, j) for i, j in G if not D[i].keys() & D[j].keys()}
    return G, free, [init, *profile]


class Palette:
    def __init__(self, mask=0, base=False):
        A = blocks(mask, base)
        q = size(mask) + 1
        need(len(A) == q and all(A), "alphabet size")
        P = {x for x in ALL if not base or not all(x)}
        ids = {x: i for i, h in enumerate(A) for x in h}
        need(set(ids) == P and sum(map(len, A)) == len(P), "partition")
        D = [{} for _ in A]

        def output(x):
            return report(x, mask) + ((int(not x[1]),) if base else ())

        O = [output(min(h)) for h in A]
        moves = 0
        for x, i in ids.items():
            need(output(x) == O[i], "visible output")
            for a, y in E[x].items():
                if y not in P:
                    continue
                moves += 1
                need(D[i].setdefault(a, ids[y]) == ids[y], "update rule")
        G, F, self.rounds = relation(D, O)
        need(G == F and len(F) == (1 if base else degree(mask)), "collision degree")
        ctr = max(Counter(y for e in F for y in e), key=lambda i: sum(i in h for h in F))
        v = sorted({i for h in F for i in h if i != ctr})
        need(set(F) == {tuple(sorted((ctr, i))) for i in v}, "star center")
        idx = [ctr, *v] + [i for i in range(q) if i != ctr and i not in v]
        rank = {i: k for k, i in enumerate(idx)}
        self.id = {x: rank[i] for x, i in ids.items()}
        self.B = q - 1
        self.d = len(v)
        self.D = [{a: rank[k] for a, k in D[i].items()} for i in idx]
        self.O = [O[i] for i in idx]
        self.cuts = P
        self.moves = moves
        self.start = self.id[START]
        self.center = sorted(A[ctr])
        for j in range(1, self.d + 1):
            need(self.O[0] == self.O[j] and self.D[0].keys().isdisjoint(self.D[j]), "bad leaf")
        seen = {START}
        todo = list(seen)
        while todo:
            x = todo.pop()
            for u, y in E[x].items():
                if y in P:
                    need(self.D[self.id[x]][u] == self.id[y], "physical step")
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
        need(seen == P, "reachability")

    def stats(self):
        return dict(
            cuts=len(self.cuts),
            labels=len(self.D),
            moves=self.moves,
            transitions=sum(map(len, self.D)),
            center=self.center,
            leaves=self.d,
            pruning=self.rounds,
        )


@lru_cache(None)
def palette(mask=0, base=False):
    return Palette(mask, base)


def test():
    return [dict(mask=m, **palette(m, b).stats()) for b in (True, False) for m in range(1 if b else 8)]


if __name__ == "__main__":
    print(test())
