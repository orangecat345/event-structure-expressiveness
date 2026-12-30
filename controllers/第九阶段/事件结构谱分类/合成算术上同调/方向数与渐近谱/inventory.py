"""Count each type of vertex, code and test word of the short construction.
The full event lists are used as independent checks at 9 and 16 old names.
The 64-name calculation is symbolic and does not materialize the graph."""

from collections import Counter
from realization import pair_data, need, fingerprint, full_pair
from itertools import product, combinations


def inventory(n, t, m, route):
    V, E, X, Y = pair_data(n, t, m)
    v = len(V)
    u = len(E)
    l = v + u
    core = 2 * v + 1 + l
    groups = v + 2 + l + u
    codes = groups + v + 2
    width = groups.bit_length()
    cnt = Counter({"root": 1})
    for i in range(v + 1):
        cnt[f"H{i}"] += 1
    for z, I in enumerate(E + [(i, v) for i in range(v)]):
        k = len(I) - 1
        cnt[f"H{I[0]}"] += 5
        for w in I[1:]:
            cnt[f"H{w}"] += 2
        cnt[f"D{z}"] += k + 1 + int(k == 2)
        if k == 2:
            cnt[f"g{z}_1"] += 1
    if route:
        for i in range(v + 1):
            cnt[f"H{i}"] += 1 + int(i < v)
        for j in range(l):
            cnt[f"D{j}"] += 1
    need(len(cnt) == groups, "tag groups")
    main = sum(cnt.values())
    sides = v + 1 + 8 * u + 6 * v + (2 * v + 1) * int(route)
    low = l + v * int(route)
    need(main == v + 2 + 14 * u + 9 * v + int(route) * core, "point count")
    # Every main point has a two-step d-test. Every 0 bit of a tag
    # creates two configurations and every 1 bit creates one.
    probes = sum(x * (2 + 2 * width - i.bit_count()) for i, (_, x) in enumerate(sorted(cnt.items()), 1))
    probes += 2 * sides - low
    points = main + probes
    diamonds = 2 * u + v
    starts = v + 1 + 4 * u + 3 * v
    alphabet = starts + int(route) + 3 * u + 2 * v + width + 2
    rows = starts + core * int(route) + 8 * u + 4 * v + (codes - 2) * (1 + width) + 2 * v + 1 + 1
    A = dict(
        events=points - 1 - diamonds,
        points=points,
        steps=points - 1 + diamonds,
        alphabet=alphabet,
        incomparable_pairs=diamonds,
        height=max(5, core + 2) if route else 5,
        concurrency=2,
        codes=codes,
        incidences=points + l,
        rows=rows,
        width=2,
        private_labels=codes,
        tags=groups,
        forced_incidences=2 * l,
    )
    return dict(
        n=n,
        t=t,
        m=m,
        route=route,
        common=A,
        triples=[len(X), len(Y)],
        binary=l + 2 * v,
        switches=u,
        toggled=len(X ^ Y),
        changed_slots=2 * len(X ^ Y),
        active_digest=[fingerprint(sorted(W)) for W in (X, Y)],
        base_sizes=[v, m],
        tag_bits=width,
        main=main,
    )


def compare(n, t, m, route):
    Z = inventory(n, t, m, route)
    T = full_pair(n, t, m, route)
    need(all(Z[k] == T[k] for k in ("toggled", "changed_slots", "switches")), "switch mismatch")
    for i, s in enumerate(("first", "second")):
        A = T[s]
        for k, a in Z["common"].items():
            need(A[k] == a, ("count mismatch", k, A[k], a))
        need(dict(A["forbidden"]) == {2: Z["binary"], 3: Z["triples"][i]}, "forbidden count")
    return dict(symbolic=Z, explicit=T)


def grid64():
    n, t, m = 4, 3, 16
    V, E, X, Y = pair_data(n, t, m)
    # Independent forbidden-set test by covering every face with an explicit
    # maximal rectangle. All pairs occur in both sides.
    idx = {v: i for i, v in enumerate(V)}
    Xu = set()
    Yu = set()
    for box in product(list(combinations(range(n), 2)), repeat=t):
        Xu.update(combinations(sorted(idx[w] for w in product(*box)), 3))
    for a, b in combinations(range(m), 2):
        Yu.update(combinations([i for i in range(len(V)) if i % m in (a, b)], 3))
    need(Xu == {e for i, e in enumerate(E) if i not in X}, "X active terms")
    need(Yu == {e for i, e in enumerate(E) if i not in Y}, "Y active terms")
    # Both partitions into eight classes use the full capacity of every
    # color class. The extra universal name is a ninth singleton.
    for i, W in enumerate((X, Y)):

        def color(x):
            return tuple(a // 2 for a in V[x]) if not i else x % m // 2

        need(len(set(color(x) for x in range(64))) == 8, "missing color")
        need(all(len({color(x) for x in E[j]}) > 1 for j in W), "invalid coloring")
    return inventory(n, t, m, False)


if __name__ == "__main__":
    import json

    print(json.dumps(grid64(), sort_keys=True))
