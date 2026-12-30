"""Independent proof of the obstruction list. It replays forced equalities
using union-find and the 263-point physical transition graph. It then
constructs *all* maximal permitted assignments by deleting one vertex
from a forbidden subset, retaining inclusion-maximal sets at each step."""

from directions import *
from cycle import flags, E, START


def point(i):
    return (0, i) if i < 256 else (i - 255, 0)


def index(x):
    return x[1] if x[0] == 0 else x[0] + 255


actions = [{i: index(y) for i, y in E[point(x)].items() if not all(y)} for x in range(263)]
outputs = [(flags(point(x)), point(x)[1] == 0) for x in range(263)]


def machine():
    for back in [False, True]:
        adj = [set() for _ in actions]
        for i, g in enumerate(actions):
            for j in g.values():
                if back:
                    adj[j].add(i)
                else:
                    adj[i].add(j)
        U = {index(START)}
        T = list(U)
        while T:
            for j in adj[T.pop()]:
                if j not in U:
                    U.add(j)
                    T.append(j)
        need(len(U) == 263, "not a strong physical domain")
    need(all(index(point(i)) == i for i in range(263)), "state names")
    return dict(physical=len(actions), steps=sum(map(len, actions)))


def direct(A, T):
    # Partial transitions kept at each current representative. Identification
    # of two classes forces the targets of every shared outgoing action.
    D = list(range(263))
    out = [w.copy() for w in actions]

    def root(x):
        while D[x] != x:
            D[x] = D[D[x]]
            x = D[x]
        return x

    todo = [(min(A[j]), x) for j in sorted(T) for x in A[j]]
    while todo:
        x, y = map(root, todo.pop())
        if x == y:
            continue
        D[y] = x
        for a, z in out[y].items():
            if a in out[x]:
                todo.append((z, out[x][a]))
            else:
                out[x][a] = z
    block = defaultdict(set)
    for x in range(263):
        block[root(x)].add(x)
    for b in block.values():
        if len(b) > 1 and not any(b <= h for h in A):
            return None
    return frozenset(frozenset(b) for b in block.values() if len(b) > 1)


def check(A, T, sol):
    need(sol is not None, "no partition")
    P = list(sol)
    P += [frozenset([x]) for x in set(range(263)) - set().union(*P)]
    D = {x: j for j, c in enumerate(P) for x in c}
    need(len(D) == 263 == sum(map(len, P)), "partition")
    need(all(frozenset(A[j]) in P for j in T), "missing data")
    for c in P:
        if len(c) > 1:
            need(any(c <= g for g in A), "outside family")
        need(len({outputs[x] for x in c}) == 1, "ambiguous output")
        nxt = {}
        for x in c:
            for a, y in actions[x].items():
                need(nxt.setdefault(a, D[y]) == D[y], "ambiguous transition")
    return len(P)


def maximal_sets(n, bad):
    allowed = [frozenset(range(n))]
    for e in bad:
        candidates = set()
        for g in allowed:
            if e <= g:
                candidates.update(g - {j} for j in e)
            else:
                candidates.add(g)
        allowed = []
        for w in sorted(candidates, key=lambda x: (-len(x), sorted(x))):
            if not any(w <= z for z in allowed):
                allowed.append(w)
    return allowed


def certify(X, neg):
    A = X.A
    bad = [frozenset(e) for e in neg]
    for w in bad:
        need(direct(A, w) is None, "false negative")
        need(all(direct(A, w - {x}) is not None for x in w), "nonminimal")
    M = maximal_sets(len(A), bad)
    sizes = []
    for t in M:
        sol = direct(A, t)
        need(X.solve(t) == sol, "different fixed points")
        sizes.append(check(A, t, sol))
    return M, sorted(sizes)


def proofs(z):
    i, m, S, steps = z
    A = dict(L.cases(i))[m]
    pairs = set()
    for pair, how in steps:
        x, y = pair
        if how[0] == "block":
            need(how[1] in S and {x, y} <= A[how[1]], "missing hypothesis")
        elif how[0] == "return":
            _, k, p = how
            need(p in pairs and sorted([actions[t][k] for t in p]) == [x, y], "bad transition")
        else:
            h, p, q = how
            need(
                h == "join"
                and p in pairs
                and q in pairs
                and set(p) ^ set(q) == {x, y}
                and len(set(p) & set(q)) == 1,
                "bad join",
            )
        pairs.add(pair)
    x, y = steps[-1][0]
    need(
        not any({x, y} <= a for a in A) or any((x in A[j]) != (y in A[j]) for j in S), "no contradiction"
    )
    return z


def symmetry():
    need(len(set(map(tuple, PALL))) == 96, "symmetries")
    for P in PALL:
        # A return of type j blocks exactly the two register bits other than
        # the bit numbered 3-j. The bit numbering reverses a,b,c.
        a = {b: P[1 << b].bit_length() - 1 for b in range(8)}
        a.update({8 + i: 8 + 3 - a[2 * (3 - i)] // 2 for i in range(3)})
        a[11] = 11

        def regs(x):
            return sum(1 << (a[i + 8] - 8) for i in range(3) if x >> i & 1)

        Q = P + [255 + regs(i) for i in range(1, 8)]
        need(sorted(Q) == list(range(263)) and sorted(a.values()) == list(range(12)), "permutation")
        for x, t in enumerate(actions):
            need(actions[Q[x]] == {a[b]: Q[y] for b, y in t.items()}, "domain action")
            (b, c), d = outputs[x]
            need(outputs[Q[x]] == ((regs(b), c), d), "result action")
    return dict(group=len(PALL), cuts=sum(len(P) + 7 for P in PALL))
