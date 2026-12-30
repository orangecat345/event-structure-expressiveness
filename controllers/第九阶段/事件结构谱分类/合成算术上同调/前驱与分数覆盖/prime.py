"""A labelled prime event structure, rebuilt from strict histories and
incomparable non-conflicting pairs. Events are not action names."""

from itertools import combinations
from layered import need, cells, fingerprint


class EventSet:
    def __init__(self):
        self.names = []
        self.past = []
        self.co = []
        self.config = {}
        self.owner = {}
        self.out = {}
        self.steps = {}
        self.new("s", frozenset(), ["S"])

    def new(self, z, C, H, bit=0):
        need(z not in self.config and H, "configuration name")
        self.config[z] = frozenset(C)
        self.owner[z] = tuple(sorted(H))
        self.out[z] = bit
        self.steps[z] = {}
        return z

    def event(self, a, C):
        i = len(self.names)
        self.names.append(a)
        self.past.append(frozenset(C))
        self.co.append(set())
        return i

    def arc(self, x, i, y):
        a = self.names[i]
        need(a not in self.steps[x], ("ambiguous input", x, a))
        self.steps[x][a] = y

    def after(self, x, a, y, H, bit=0):
        i = self.event(a, self.config[x])
        self.new(y, self.config[x] | {i}, H, bit)
        self.arc(x, i, y)
        return y

    def choice(self, y, H):
        return self.after("s", "start_" + y, y, H)

    def grid(self, x, chains, point):
        # A product of nonempty chains, all other incomparables conflict.
        from itertools import product

        base = self.config[x]
        axes = []
        for L in chains:
            C = base
            J = []
            for a in L:
                i = self.event(a, C)
                C = C | {i}
                J.append(i)
            for K in axes:
                for i in J:
                    for j in K:
                        self.co[i].add(j)
                        self.co[j].add(i)
            axes.append(J)
        M = {(0,) * len(axes): x}
        for pos in product(*(range(len(L) + 1) for L in axes)):
            if not any(pos):
                continue
            C = base.union(*(L[:j] for j, L in zip(pos, axes)))
            y, H = point(pos)
            M[pos] = self.new(y, C, H)
            for i, k in enumerate(pos):
                if k:
                    self.arc(M[pos[:i] + (k - 1,) + pos[i + 1 :]], axes[i][k - 1], y)
        return M

    def read(self, x, a, v):
        # Test roots with bit 0 can be told from original states using "done".
        y = f"*{x}:{a}"
        self.after(x, a, y, ["stop" if v else "test"], v)
        if v == 0:
            self.after(y, "done", y + "^", ["stop"], 1)

    def diagnose(self):
        def group(k):
            if k[0] in ("H", "F"):
                return k[0]
            if k == "U" or k == "T":
                return "output"
            if k == "P" or k.startswith("D"):
                return "payload"
            return k

        J = {x: group(H[0]) for x, H in self.owner.items()}
        ids = {v: i for i, v in enumerate(sorted(set(J.values())))}
        local = {
            g: sorted(set(k for x, H in self.owner.items() if J[x] == g for k in H))
            for g in ("F", "H", "output", "payload")
        }
        types = {g: set() for g in ids}
        for x, H in self.owner.items():
            need(all(group(k) == J[x] for k in H), "group")
            types[J[x]].add(H)
        for A in types.values():
            need(
                all(set(a) & set(b) for a, b in combinations([H for H in A if len(H) > 1], 2)),
                "probe types",
            )
        for x, g in J.items():
            H = self.owner[x]
            for i in range((len(ids) - 1).bit_length()):
                self.read(x, "bit" + str(i), (ids[g] >> i) & 1)
            for k in local.get(g, []):
                if len(H) == 1 or k not in H:
                    self.read(x, "ask" + k, int(k in H))
            self.read(x, "done", 0)
        return dict(original=len(J), groups=len(ids), bits=(len(ids) - 1).bit_length())

    def validate(self):
        # Every pair of distinct events is related by strict order, co, or
        # conflict. All principal ideals and all declared concurrent pairs
        # have consistent downward closures. This implies hereditary conflict.
        by_id = {A: x for x, A in self.config.items()}
        need(len(by_id) == len(self.config) and by_id[frozenset()] == "s", "configuration duplicates")

        def ok(i, j):
            return i == j or j in self.co[i] or i in self.past[j] or j in self.past[i]

        width = 1
        count = 0
        for i, A in enumerate(self.past):
            L = self.co[i]
            need(all(j < i and self.past[j] <= A for j in A), "causal closure")
            need(
                not A & L and i not in L and all(i in self.co[j] and i not in self.past[j] for j in L),
                "irreflexive symmetry",
            )
            need(
                all(ok(a, b) for a, b in combinations(A, 2))
                and all(all(ok(j, k) for k in A) for j in L),
                "conflicting causes",
            )
            # An enabling consists of A plus some co-neighbours. There
            # can be no successors of i in the configuration before i.
            L = sorted(L)
            for m in range(1 << len(L)):
                N = [L[e] for e in cells(m)]
                C = A.union(N)
                if not all(self.past[j] <= C for j in N) or not all(
                    ok(a, b) for a, b in combinations(N, 2)
                ):
                    continue
                x = by_id[C]
                y = by_id[C | {i}]
                need(self.steps[x][self.names[i]] == y, "extra enabled event")
                count += 1
            # Width may also be attained by a subset of co-neighbours
            # that is not downward closed.
            for m in range(1 << len(L)):
                N = [L[e] for e in cells(m)]
                if all(b in self.co[a] for a, b in combinations(N, 2)):
                    width = max(width, 1 + len(N))
        need(count == sum(map(len, self.steps.values())), "surplus steps")
        todo = ["s"]
        seen = set(todo)
        for x in todo:
            for y in self.steps[x].values():
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        need(seen == set(self.config), "not reached")
        return dict(
            events=len(self.names),
            points=len(seen),
            arcs=count,
            concurrency=width,
            co=sum(map(len, self.co)) // 2,
            height=max(map(len, by_id)),
            alphabet=len(set(self.names)),
            order=fingerprint(
                [[a, sorted(p), sorted(L)] for a, p, L in zip(self.names, self.past, self.co)]
            ),
        )

    def export(self, S):
        H = {}
        for x, B in self.owner.items():
            for k in B:
                H.setdefault(k, []).append(x)
        return dict(
            spec=S,
            root="s",
            target="U",
            blocks={k: sorted(v) for k, v in H.items()},
            output=self.out,
            edges=self.steps,
        )

    def source(self):
        return dict(
            events=[[a, sorted(p), sorted(L)] for a, p, L in zip(self.names, self.past, self.co)],
            configs={x: [sorted(p), list(self.owner[x]), self.out[x]] for x, p in self.config.items()},
        )
