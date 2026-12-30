"""Synthesize and replay a concrete two-layer controller."""

from collections import defaultdict, deque
from visible import full, need, theory


def images(H):
    edges = []
    O = [set() for x in full]
    for i, g in enumerate(H):
        for x in g:
            O[x].add(i)
    for g in H:
        D = defaultdict(set)
        for x in g:
            for a, y in full[x].items():
                D[a].add(y)
        edges.append(D)
    return O, edges


def network(H, S, T, C):
    # For each primary row, send every legal image to all permitted
    # target blocks (one in each phase) unless a private extra is required.
    O, ed = images(H)
    need(all(0 < len(x) <= 2 for x in O), "width of maximal family")
    slot = []
    for i, g in enumerate(S):
        (owner,) = set.intersection(*(O[x] for x in g))
        need(all(O[x] == {owner} for x in g), "spare touches shared point")
        slot.append(owner)
    primary = [{}, {}]
    for i, d in enumerate(ed):
        for a, V in d.items():
            J = sorted(set.intersection(*(O[x] for x in V)))
            need(0 < len(J) <= 2, "primary target")
            for c in [0, 1]:
                primary[c][i, a] = J[c % len(J)]
            for j, g in enumerate(S):
                if V <= g:
                    need(len(J) == 1 and primary[C[j]][i, a] < 51, "ambiguous spare entry")
                    primary[C[j]][i, a] = 51 + j
    for t, g in enumerate(S):
        U = defaultdict(set)
        for y in g:
            for a, x in full[y].items():
                U[a].add(x)
        for a, V in U.items():
            if (t, a) in T:
                j = T[t, a]
            else:
                j = min(set.intersection(*(O[x] for x in V)))
            if j < 51:
                need(V <= H[j], "spare target")
            else:
                need(V <= S[j - 51] and C[t] == C[j - 51], "spare continuation")
            primary[C[t]][51 + t, a] = j
    return primary, slot


def replay(H, S, T, C, r=2, emit=False):
    N, slot = network(H, S, T, C)

    def idx(c, i):
        return c * 51 + i if i < 51 else r * 51 + (i - 51)

    def step(c, i, k):
        if k == 12:
            y = (c + 1) % r
            return y, i if i < 51 else slot[i - 51]
        j = N[1 if c == 1 else 0][i, k]
        return c, slot[j - 51] if c > 1 and j >= 51 else j

    M = H + list(S)
    need(r >= 2, "two visible states needed")
    need(all(len({theory[x] for x in g}) == 1 for g in M), "mixed report")
    size = sum(len(h) for h in H) * r + sum(len(t) for t in S)
    start = (0, 0, next(i for i, g in enumerate(H) if 0 in g))
    q = deque([start])
    seen = {start}
    while q:
        x, c, i = q.popleft()
        for a, y in (*full[x].items(), (12, x)):
            d, j = step(c, i, a)
            need(y in M[j] and (j < 51 or C[j - 51] == d), "incorrect transition")
            w = (y, d, j)
            if w not in seen:
                q.append(w)
                seen.add(w)
    if size != len(seen):
        bad = [
            (x, c, i)
            for c in range(r)
            for i, g in enumerate(M)
            if i < 51 or C[i - 51] == c
            for x in g
            if (x, c, i) not in seen
        ]
        raise AssertionError(("unreached", bad[:4], S, T, C))
    if not emit:
        return size
    t = 51 * r + len(S)
    rows = [None] * t
    for c in range(r):
        for i, g in enumerate(M):
            if i >= 51 and C[i - 51] != c:
                continue
            aList = set.union(*(set(full[x]) for x in g)) | {12}
            rows[idx(c, i)] = dict(
                phase=c,
                support=sorted(g),
                output=(*theory[min(g)], c),
                moves=[idx(*step(c, i, k)) if k in aList else None for k in range(13)],
            )
    return dict(start=idx(0, start[2]), rows=rows, states=t, incidences=size)
