"""Exact coloring with graph lower certificates and hyperedge checks."""

N = 44


def bitset(t):
    return sum(1 << j for j in t)


def atoms(m):
    while m:
        b = m & -m
        m -= b
        yield b.bit_length() - 1


def color(edges):
    G = [0] * N
    F = [[] for _ in G]
    for h in edges:
        if len(h) == 1:
            return 0, 0, None
        if len(h) == 2:
            i, j = h
            G[i] |= 1 << j
            G[j] |= 1 << i
        else:
            for i in h:
                F[i].append(bitset(h - {i}))
    H = sorted([i for i in range(N) if G[i] or F[i]], key=lambda i: -G[i].bit_count())

    def greedy_clique():
        ans = []
        for u in H:
            if all(G[u] >> i & 1 for i in ans):
                ans.append(u)
        return ans

    Q = greedy_clique()

    def more(R, S):
        if S.bit_count() + len(R) <= len(Q):
            return
        if not S:
            if len(R) > len(Q):
                Q[:] = R
            return
        while S:
            if S.bit_count() + len(R) <= len(Q):
                break
            v = (S & -S).bit_length() - 1
            S ^= 1 << v
            more(R + [v], S & G[v])

    more([], bitset(H))

    def solve(c, withhigh=True):
        taken = [1 << i for i in Q] + [0] * (c - len(Q))
        tail = [i for i in H if i not in Q]

        def valid(j, t):
            if t & G[j]:
                return False
            if withhigh:
                for e in F[j]:
                    if e & t == e:
                        return False
            return True

        def rec(left, q):
            if not left:
                return tuple(taken)
            # Minimum remaining values. Unused colors are interchangeable.
            w = None
            n = c + 2
            for j in left:
                t = [a for a in range(min(c, q + 1)) if valid(j, taken[a])]
                if not t:
                    return None
                if len(t) < n:
                    w = j
                    n = len(t)
                    choices = t
                if n == 1:
                    break
            l = left.copy()
            l.remove(w)
            for a in choices:
                taken[a] += 1 << w
                r = rec(l, max(q, a + 1))
                if r:
                    return r
                taken[a] -= 1 << w
            return None

        return rec(tail, len(Q))

    r = len(Q)
    ans = solve(r)
    if not ans:
        if not solve(r, False):
            key = "graph"
        else:
            key = "higher"
        while not ans:
            r += 1
            ans = solve(r)
    else:
        key = "clique"
    return len(Q), r, (key, tuple(Q), ans)
