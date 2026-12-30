"""Finite prime event structures made from chains, rectangles and conflicts.
Causality is given by the strict predecessor down-set of each event.
Two incomparable events are in conflict unless declared concurrent.
The checker reconstructs every enabling and compares with the configuration graph."""

from collections import defaultdict


def need(test, reason):
    if not test:
        raise AssertionError(reason)


class Prime:
    def __init__(self):
        self.steps = {}
        self.past = []
        self.names = []
        self.co = defaultdict(set)
        self.config = {}
        self.owners = {}
        self.bit = {}
        self.src = {}
        self.add("root", frozenset(), ("root",))

    def add(self, key, cut, labels, out=0):
        need(key not in self.config and labels, "distinct, covered configuration")
        self.steps[key] = {}
        self.config[key] = cut
        self.owners[key] = tuple(labels)
        self.bit[key] = out
        return key

    def event(self, label, past):
        i = len(self.past)
        self.past.append(past)
        self.names.append(label)
        return i

    def fire(self, x, e, y):
        a = self.names[e]
        need(a not in self.steps[x], ("ambiguous action", a, x))
        self.steps[x][a] = (e, y)

    def child(self, x, a, y, t, out=0):
        p = self.config[x]
        e = self.event(a, p)
        self.add(y, p | {e}, t, out)
        self.fire(x, e, y)
        return y

    def rectangle(self, start, word, other, cells):
        # Both axes begin at start. A grid edge reused at many configurations
        # represents a single event, not one fresh event for each history.
        def chain(w):
            L = []
            p = self.config[start]
            for a in w:
                e = self.event(a, p)
                L.append(e)
                p = p | {e}
            return L

        U, V = chain(word), chain(other)
        for a in U:
            for b in V:
                self.co[a].add(b)
                self.co[b].add(a)
        grid = {(0, 0): start}
        for i in range(len(U) + 1):
            for j in range(len(V) + 1):
                if not (i or j):
                    continue
                y, t = cells(i, j)
                p = self.config[start].union(U[:i], V[:j])
                grid[i, j] = self.add(y, p, t)
                if i:
                    self.fire(grid[i - 1, j], U[i - 1], y)
                if j:
                    self.fire(grid[i, j - 1], V[j - 1], y)

    def validate(self):
        hist = {c: x for x, c in self.config.items()}
        need(len(hist) == len(self.config) and hist[frozenset()] == "root", "configuration identity")
        edges = 0
        for e, p in enumerate(self.past):
            others = self.co.get(e, set())
            need(all(d < e and self.past[d] <= p for d in p), "strict order")
            need(e not in others and not (p & others), "inconsistent independence")
            # All co-neighbours must be a chain. Compatibility of their downsets
            # and of each principal ideal proves heredity of the omitted pairs.
            L = sorted(others, key=lambda q: len(self.past[q]))
            need(all(u in self.past[v] for u, v in zip(L, L[1:])), "width above two")
            need(all(e in self.co[v] and e not in self.past[v] for v in L), "asymmetric")
            for d in p:
                need(
                    p
                    <= (
                        self.past[d] | self.co.get(d, set()) | {d} | {a for a in p if d in self.past[a]}
                    ),
                    "conflicting past",
                )
            need(
                all(self.past[v] <= p | others and p <= self.past[v] | self.co[v] for v in L),
                "conflict heredity",
            )
            c = p
            for z in range(len(L) + 1):
                if z:
                    c = c | {L[z - 1]}
                # Every enabling is the past plus an initial segment of
                # the co-neighbour chain, and each such segment is legal.
                x = hist[c]
                y = hist[c | {e}]
                need(self.steps[x].get(self.names[e]) == (e, y), "incorrect reconstructed edge")
                edges += 1
        need(edges == sum(map(len, self.steps.values())), "extra edges")
        reached = {"root"}
        q = ["root"]
        while q:
            for e, y in self.steps[q.pop()].values():
                if y not in reached:
                    reached.add(y)
                    q.append(y)
        need(len(reached) == len(hist), "unreached cut")
        return dict(
            events=len(self.past),
            points=len(hist),
            steps=edges,
            alphabet=len(set(self.names)),
            incomparable_pairs=sum(map(len, self.co.values())) // 2,
            height=max(map(len, self.config.values())),
            concurrency=2 if self.co else 1,
        )

    def blocks(self):
        H = defaultdict(set)
        for x, B in self.owners.items():
            for i in B:
                H[i].add(x)
        return {i: frozenset(g) for i, g in H.items()}

    def controller(self):
        # Build transitions from whole legal images. Check the precise
        # reachable incidence set, rather than the local cover conditions only.
        K = self.blocks()
        rows = {}
        for i, g in K.items():
            need(len({self.bit[x] for x in g}) == 1, "readout")
            opts = {}
            for x in g:
                for a, (_, y) in self.steps[x].items():
                    if a not in opts:
                        opts[a] = set(self.owners[y])
                    else:
                        opts[a].intersection_update(self.owners[y])
            for a, Z in opts.items():
                need(len(Z) == 1, ("not a forced common target", i, a, Z))
                rows[i, a] = next(iter(Z))
        s = ("root", "root")
        reached = {s}
        q = [s]
        while q:
            x, i = q.pop()
            for a, (_, y) in self.steps[x].items():
                k = rows[i, a]
                need(k in self.owners[y], "unsafe")
                z = y, k
                if z not in reached:
                    reached.add(z)
                    q.append(z)
        need(len(reached) == sum(map(len, self.owners.values())), "unattained support")
        self.rows = rows
        return dict(
            codes=len(K),
            incidences=len(reached),
            rows=len(rows),
            width=max(map(len, self.owners.values())),
        )
