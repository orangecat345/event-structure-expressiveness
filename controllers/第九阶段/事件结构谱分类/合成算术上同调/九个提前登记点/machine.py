"""A concrete one-axis controller. The root is (0,0); no cut sensor.
Every code must be used at every physical point of its declared support."""

from lift import mixed, need
from check import actions, point
from sources import assignments
from collections import defaultdict, deque
from cycle import edges, flags


def unpack(u):
    return point(u) if u < 263 else mixed((u - 263) // 3, (u - 263) % 3 + 1)


univ = [unpack(x) for x in range(272)]
reverse = {s: i for i, s in enumerate(univ)}
full = [{a: reverse[y] for a, y in edges(x)} for x in univ]
theory = [flags(x) for x in univ]


def make(A, extra=(), lift=None):
    M = list(map(set, A)) + [{256 + i} for i in range(7)]
    if lift is not None:
        for n, three in enumerate(lift):
            for k, choice in enumerate(three):
                for j in choice:
                    M[j].add(263 + 3 * n + k)
    M.extend(map(set, extra))
    return M


def parts(M, domain):
    owners = [set() for x in range(len(domain))]
    for j, g in enumerate(M):
        for x in g:
            owners[x].add(j)
    if not all(1 <= len(h) <= 2 for h in owners):
        return None
    # Every label has a unique output. Maximal labels of the first 51 are antichains.
    need(all(len({theory[x] for x in g}) == 1 for g in M), "outputs")
    # Source label and legal input determine a whole subset of one target label.
    possible = {}
    const = {}
    ins = {(x, j): [] for j, v in enumerate(M) for x in v}
    fixed = {(0, next(iter(owners[0])))}
    need(len(owners[0]) == 1, "fixed empty start")
    for j, g in enumerate(M):
        T = defaultdict(set)
        for x in g:
            for a, y in domain[x].items():
                T[a].add(y)
        for a, w in T.items():
            Z = sorted(set.intersection(*(owners[y] for y in w)))
            if not Z:
                return None
            if len(Z) == 1:
                const[j, a] = Z[0]
                fixed.update((x, Z[0]) for x in w)
            else:
                possible[j, a] = Z
                for d in Z:
                    for x in w:
                        ins[x, d].append((j, a, d))
    return [tuple(v) for s, v in ins.items() if s not in fixed], possible, const


def replay(M, domain, table):
    q = deque([(0, next(i for i, g in enumerate(M) if 0 in g))])
    seen = set(q)
    while q:
        x, j = q.popleft()
        for a, y in domain[x].items():
            d = table[j, a]
            need(y in M[d], "outside declared block")
            w = y, d
            if w not in seen:
                q.append(w)
                seen.add(w)
    return seen == {(x, j) for j, g in enumerate(M) for x in g}


def controller(M, domain):
    ans = parts(M, domain)
    if ans is None:
        return None
    req, P, D = ans
    res = assignments(req, {})
    if res is None:
        return None
    table = {**D, **{k: res.get(k, w[0]) for k, w in P.items()}}
    need(replay(M, domain, table), "incidences not reached")
    return table


def primary(A, S, t):
    val = defaultdict(set)
    for w in t:
        for a, v, J in w[:-1]:
            val[v].update(J)
    if 50 in S:
        val[50].add(262)
        val[43].add(255)
    return [frozenset(w) for w in val.values()]


def match(A, P, U):
    for s, (_, r, t) in zip(P, U):
        E = primary(A, s, t)
        if controller(make(A, E), actions) is not None:
            return E
    return None
