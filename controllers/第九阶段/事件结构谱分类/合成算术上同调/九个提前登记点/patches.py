"""Add only incident actions, in a way that works simultaneously for every
choice on the other two register routes. Replay independently from reset."""

from lift import need
from check import actions
from bill import allocation, spares
from machine import controller, full, make, replay, theory
from collections import Counter


def setup(A, E):
    M = make(A, E)
    D = controller(M, actions)
    need(D is not None, "base control")
    need(all(any(g <= h for h in M[:51]) for g in M[51:]), "enlarged family")
    return M, D


class Patch:
    def __init__(self, M, D, x):
        self.M, self.D, self.X = M, D, x
        self.n = x.n
        p, q, h = x.p, x.q, x.h
        self.a, self.b = p.bit_length() - 1, q.bit_length() - 1
        self.reg = 8 + x.n
        self.end = 43 + (1 << x.n)
        starts = []
        for v in [p, q, h]:
            (k,) = [j for j, g in enumerate(M) if v in g]
            starts.append(k)
        self.s, f, self.d = starts
        need(f == self.s, "original twins")
        self.input = min((j, k) for (j, k), v in D.items() if v == self.d)
        # Every transition to d has the single image h. There are >=2.
        need(sum(v == self.d for v in D.values()) >= 2 and M[self.d] == {h}, "double origin")
        for t, k in [(p, self.b), (q, self.a)]:
            need(
                any(
                    i != self.d and dest == self.s and any(actions[z].get(a) == t for z in M[i])
                    for (i, a), dest in D.items()
                ),
                "backup single source",
            )
        need((self.s, self.reg) not in D and (self.d, self.reg) not in D, "base early edge")

    def apply(self, s, offset):
        x = self.X
        u, v, w = s
        (e, m), (root, R, c, d) = allocation(x.target, u, v, w)
        E = spares(x, s)
        p, q, h = x.p, x.q, x.h
        w0 = w[0]
        patch = {(self.s, self.reg): root, (self.d, self.reg): w0}
        if e:
            patch[self.input] = offset
            patch[offset, self.reg] = w[1]
            patch[offset, self.a] = patch[offset, self.b] = self.s
        for j, new in enumerate(sorted(c | d)):
            code = offset + e + j
            patch[code, self.reg] = new
            if new in c:
                patch[self.d, self.b] = code
                patch[code, self.a] = self.D[self.s, self.a]
            if new in d:
                patch[self.d, self.a] = code
                patch[code, self.b] = self.D[self.s, self.b]
        for G, a in [(u, self.a), (v, self.b)]:
            for i in G:
                need((i, a) not in self.D, "single output overwrites base")
                patch[i, a] = self.end
        for i, (j, k) in zip(w, R):
            for t, r in [(self.b, j), (self.a, k)]:
                need(self.D.get((i, t), r) == r, "double conflicts with base")
                patch[i, t] = r
        need(len(E) == e + m, "cost of patch")
        return E, patch

    def check(self, s):
        # Local forward and backward checks on every candidate, no sampling.
        off = len(self.M)
        E, T = self.apply(s, off)
        G = {x: j for j, u in enumerate(E, off) for x in u}
        p, q, h = self.X.p, self.X.q, self.X.h
        if h in G:
            need(T[self.input] == G[h], "not entered")
        for j, k in [(p, self.b), (q, self.a)]:
            need(j not in G or T[self.d, k] == G[j], "not on second return")
        z = 263 + 3 * self.n
        parts = {y: set(s[y - z]) for y in range(z, z + 3)}
        incoming = {y: set() for y in parts}
        for t, w in [(p, self.s), (q, self.s), (h, self.d)]:
            for label in {w, G.get(t, w)}:
                a = full[t][self.reg]
                arrival = T[label, self.reg]
                incoming[a].add(arrival)
        for y in reversed(range(z, z + 3)):
            need(incoming[y] == parts[y], "mixed support not exact")
            for j in incoming[y]:
                for a, k in full[y].items():
                    v = T[j, a]
                    if k in incoming:
                        incoming[k].add(v)
                    else:
                        need(v == self.end and self.M[v] == {k}, "end registration")
        for j, g in enumerate(E, off):
            for t in g:
                for a, y in full[t].items():
                    code = T[j, a]
                    if y in parts:
                        need(code in parts[y], "extra registration")
                    else:
                        need(y in self.M[code], "extra return")
        return set(T)


def patched(A, base, Z, opts):
    M, D = setup(A, base)
    Q = [Patch(M, D, x) for x in Z]
    E = list(base)
    r = D.copy()
    for p, s in zip(Q, opts):
        F, T = p.apply(s, 51 + len(E))
        E.extend(F)
        r.update(T)
    C = make(A, E, opts)
    need(replay(C, full, r), "patched replay")
    need(all(len({theory[x] for x in g}) == 1 for g in C), "answer")
    need(all(any(e <= g for g in C[:51]) for e in E), "new maximal block")
    need(max(Counter(x for g in C for x in g).values()) == 2, "width")
    return C, r
