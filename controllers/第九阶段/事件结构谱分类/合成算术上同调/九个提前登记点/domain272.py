"""Cross-check base reachability, physical co-observation, the admissible
supports and every local lift. All 272 points and legal inputs are explicit."""

from lift import need, sizes, ALL
from machine import full, univ, theory, make
from sources import assignments, choices, clauses, reachable
from itertools import combinations, product
from collections import defaultdict
from functools import lru_cache


@lru_cache(None)
def separate():
    N = len(full)
    bad = {(x, y) for x in range(N) for y in range(N) if theory[x] != theory[y]}
    while True:
        new = {
            (x, y)
            for x in range(N)
            for y in range(N)
            if (x, y) not in bad
            and any((full[x][a], full[y][a]) in bad for a in full[x].keys() & full[y].keys())
        }
        if not new:
            break
        bad.update(new)
    need(len(univ) == len(set(univ)) == len(ALL) == 272 and set(univ) == set(ALL), "physical states")
    need(all((x, y) in bad for x in range(263, 272) for y in range(256, 263)), "special separation")
    return bad


def base_choices(A):
    # No coverage clauses. Directly enumerate complete successor tables and
    # compute the least reachable subset from the post-publication label.
    O, base, fs = choices(A)
    n = 0
    for xs in product(*fs.values()):
        n += int(reachable(A, dict(zip(fs, xs))))
    req, empty = clauses(A)
    need((n > 0) == (assignments(req, {}) is not None), "direct reach disagreement")
    return dict(free=len(fs), winners=n, lost=empty, clauses=len(req))


def direct_options(A, n):
    # The only changed targets of an old input are new registration targets.
    # Everything else here uses the original 272-point edges, not the formula
    # for pairs of masks and not the candidates computed by loc().
    d = separate()
    Z = 263 + 3 * n
    T = range(Z, Z + 3)
    old = A + [{256 + j} for j in range(7)]
    C = [{j for j, g in enumerate(old) if all((x, u) not in d for u in g)} for x in T]
    src = {(i, a): {full[x][a] for x in g if a in full[x]} for i, g in enumerate(old) for a in range(12)}
    affected = [g for g in src.values() if not g.isdisjoint(T)]
    need(affected and all(g <= set(T) for g in affected), "registration domains")

    def check_groups():
        # Each row group covers several of the new states; legality is tested on
        # the actual row plus these sources. Candidate goal is determined by the
        # new-state owners and unmodified members of each target row.
        cache = {}

        def ok(i, mask, O):
            h = (i, mask)
            if h not in cache:
                g = [Z + x for x in range(3) if mask >> x & 1]
                R = []
                if any((x, y) in d for x, y in combinations(g, 2)):
                    cache[h] = None
                else:
                    for a in set().union(*(set(full[x]) for x in g)):
                        Y = src[i, a] | {full[x][a] for x in g if a in full[x]}
                        if Z > max(Y):
                            need(any(Y <= z for z in old), "missing unmodified target")
                        else:
                            (k,) = set(Y) & set(T)
                            R.append((k - Z, {j for j in C[k - Z] if Y - {k} <= old[j]}))
                    cache[h] = R
            return cache[h] is not None and all(O[k] & s for k, s in cache[h])

        for tup in product(*(sizes(sorted(c)) for c in C)):
            O = list(map(set, tup))
            if not all(set.intersection(*(O[x - Z] for x in g)) for g in affected):
                continue
            M = defaultdict(int)
            for j, u in enumerate(tup):
                for w in u:
                    M[w] |= 1 << j
            if all(ok(i, mask, O) for i, mask in M.items()):
                yield tup

    return set(check_groups())


def model(A, T):
    return make(A, [], T)


def explicit_plan(A, T, U):
    # Complete partition on the full domain made from a direct union-find
    # closure on the chosen labels. Returns None when a class leaves the family.
    M = model(A, T)
    parent = list(range(len(full)))
    owners = [{i for i, g in enumerate(M) if x in g} for x in range(len(full))]
    outs = [dict(t) for t in full]

    def root(x):
        while x != parent[x]:
            x = parent[x]
        return x

    stack = [(min(M[i]), x) for i in U for x in M[i]]
    while stack:
        p, q = map(root, stack.pop())
        if p == q:
            continue
        owners[p] &= owners[q]
        if not owners[p]:
            return None
        parent[q] = p
        for a, y in outs[q].items():
            if a in outs[p]:
                stack.append((y, outs[p][a]))
            else:
                outs[p][a] = y
    return [root(j) for j in range(272)]
