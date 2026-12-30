"""Parse the emitted JSON as a black box. Build the physical graph from masks."""

import json, sys
from collections import defaultdict


def check(test, reason):
    if not test:
        raise ValueError(reason)


def table(t):
    points = [(0, i) for i in range(256)] + [(j, 0) for j in range(1, 8)]
    points.extend((1 << j, m << (6 - 2 * j)) for j in range(3) for m in (1, 2, 3))
    labels = {x: i for i, x in enumerate(points)}
    rows, r = t["rows"], t["r"]
    n = len(rows)
    check(n == t["price"] == 51 * r + t["extra"] and r > 1, "size")
    root = 0, 0, t["start"]
    reached = {root}
    q = [root]
    usage = defaultdict(set)
    while q:
        s, z, i = q.pop()
        check(isinstance(i, int) and 0 <= i < n, "code")
        row = rows[i]
        x, y = points[s]
        allow = 7 ^ x
        actions = {12: (s, (z + 1) % r)}
        for k, block in enumerate([7, 7, 3, 3, 5, 5, 6, 6]):
            if (1 << k) & y:
                allow &= ~block
                actions[k] = labels[x, y - (1 << k)], z
        for a in range(3):
            if allow >> a & 1:
                actions[8 + a] = labels[x + (1 << a), y], z
        if x == 7:
            actions[11] = 255, z
        check(row["phase"] == z and tuple(row["output"]) == (allow, int(x == 7), z), "readout")
        check(len(row["moves"]) == 13, "inputs")
        for a, (u, v) in actions.items():
            j = row["moves"][a]
            usage[i].add(a)
            w = u, v, j
            if w not in reached:
                reached.add(w)
                q.append(w)
    cuts = defaultdict(set)
    actual = defaultdict(set)
    for s, z, i in reached:
        cuts[s, z].add(i)
        actual[i].add(s)
    check(len(reached) == t["incidences"] and len(cuts) == 272 * r, "scope")
    check(max(map(len, cuts.values())) <= 2, "width")
    base = []
    for i, row in enumerate(rows):
        check(actual[i] and sorted(actual[i]) == row["support"], "support")
        check(usage[i] == {a for a, j in enumerate(row["moves"]) if j is not None}, "table domain")
        if i < 51 * r:
            check(row["phase"] == i // 51, "primary layer")
            if i < 51:
                base.append(actual[i])
            else:
                check(actual[i] == base[i % 51], "wrong product")
        else:
            check(any(actual[i] <= g for g in base), "new maximal support")
    check(not any(u <= v for i, u in enumerate(base) for j, v in enumerate(base) if i != j), "antichain")
    for a in range(9):
        check(
            sorted(i for i, v in enumerate(base) if 263 + a in v) == list(t["contract"][a // 3][a % 3]),
            "contract",
        )
    return dict(
        visited=len(reached),
        cuts=len(cuts),
        entries=sum(map(len, usage.values())),
        primary=[sorted(g) for g in base],
    )


if __name__ == "__main__":
    z = table(json.load(sys.stdin))
    print(json.dumps({k: v for k, v in z.items() if k != "primary"}))
