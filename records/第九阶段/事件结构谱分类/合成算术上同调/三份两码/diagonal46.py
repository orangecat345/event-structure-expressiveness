"""Extending the collision obstruction to 46 local classes on five charts for a kernel relation and a disjoint collision relation.

Variable names are physical pairs even when several charts use them.
A collision must survive common actions and saturation by the kernel.
This relaxation need not realize a global code. Only UNSAT is used.
"""

import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent))
from erase import *

import erase, tempfile


def obstacle(T=(0, 1, 2, 4, 8), budget=46):
    need(budget == 46 and 0 < len(set(T)) == len(T) and all(0 <= i < 16 for i in T), "scope")
    keys = sorted(map(key, T))
    E = [(x, y) for x in V for y in V if x[3] < y[3] and sum(p > q for p, q in zip(x[:3], y[:3])) >= 2]
    adj = {x: set() for x in V}
    for x, y in E:
        adj[x].add(y)
        adj[y].add(x)
    ids = {}
    out = []

    def var(e=None):
        if e is None:
            e = -1 - len(ids)
        return ids.setdefault(e, len(ids) + 1)

    def add(*x):
        out.append(x)

    def atmost(g, m):
        # Only forward implications for "at least j true literals so far".
        if len(g) <= m:
            return
        if m == 0:
            for a in g:
                add(-a)
            return
        if m == 1 and len(g) <= 6:
            for a, b in combinations(g, 2):
                add(-a, -b)
            return
        A = []
        for i, x in enumerate(g):
            if len(A) == m:
                add(-x, -A[-1])
            if i + 1 == len(g):
                break
            B = [var() for z in range(min(i + 1, m))]
            add(-x, B[0])
            for j, y in enumerate(A):
                add(-y, B[j])
                if j + 1 < m:
                    add(-y, -x, B[j + 1])
            A = B

    def edge(x, y, k):
        need(x[3] < y[3], "orientation")
        return var(literal(x, y, k))

    def diag(x, y, k):
        return var(("d", *literal(x, y, k)))

    for k in keys:
        ee = {(x, y): edge(x, y, k) for x, y in E}
        ee.update({(y, x): ee[x, y] for x, y in E})
        miss = [[], []]
        for x in V:
            for j in range(3):
                atmost([ee[x, y] for y in sorted(adj[x]) if y[3] == j], 1)
            for orient in range(2):
                g = [ee[x, y] for y in sorted(adj[x]) if (x[3] > y[3]) == bool(orient)]
                if g:
                    a = var()
                    add(*g, a)
                    miss[orient].append(a)
            # Complete triangles and forbidden wedges centered in layer zero.
            for y in sorted(adj[x]):
                if x[3] != 0 or y[3] != 1:
                    continue
                for z in sorted(adj[x]):
                    if z[3] != 2:
                        continue
                    a = ee[x, y]
                    b = ee[x, z]
                    c = ee.get((y, z))
                    if c:
                        add(-a, -b, c)
                        add(-c, -a, b)
                        add(-b, -c, a)
                    else:
                        add(-a, -b)
        for y in V:
            for x, z in product(sorted(adj[y]), repeat=2):
                if x[3] >= z[3] or x in adj[z] or y[3] == 0:
                    continue
                add(-ee[x, y], -ee[y, z])
        # At most five extra leaders. At five even one deletion cannot remove all D.
        a1 = var()
        for m in miss:
            need(len(m) == 40, "rank count")
            atmost(m + [-a1], budget - 41)
        # Common action in a chart. Use same named survivor when counts agree,
        # switch that coordinate for a (1,2) or (2,1) overlap.
        for x, y in E:
            for i, (a, b) in enumerate(zip(x, y)):
                if a and b:
                    l = k if a == b else k[:i] + (3 - k[i],) + k[i + 1 :]
                    add(-ee[x, y], edge(down(x, i), down(y, i), l))
        D = {(x, y): diag(x, y, k) for x, y in E}
        D.update({(y, x): D[x, y] for x, y in E})
        for x, y in E:
            add(-D[x, y], -ee[x, y])
            for i, (a, b) in enumerate(zip(x, y)):
                if a and b:
                    l = k if a == b else k[:i] + (3 - k[i],) + k[i + 1 :]
                    add(-D[x, y], diag(down(x, i), down(y, i), l))
        for y in V:
            for x, z in product(sorted(adj[y]), repeat=2):
                if x == z:
                    continue
                if (x, z) in D:
                    add(-ee[x, y], -D[y, z], D[x, z])
                else:
                    add(-ee[x, y], -D[y, z])
        # cost above baseline governed by loss of 1 or 2 classes.
        # cost 46 needs D covering number at least 2, i.e. deleting any
        # one class leaves D. At 45 a single D suffices.
        a2 = var()
        for m in miss:
            atmost(m + [-a2], 4)
        add(-a2, *(D[t] for t in E))
        top = []
        for v in V:
            e = var()
            for w in sorted(adj[v]):
                if w[3] < v[3]:
                    add(-e, -ee[w, v])
            for w in sorted(adj[v]):
                if w[3] < v[3]:
                    continue
                a = var()
                add(-a, D[v, w])
                add(-a, e)
                for y in sorted(adj[w]):
                    if y[3] < w[3]:
                        add(-a, -ee[w, y])
                top.append((v, w, a))
        for v in V:
            add(-a1, *(a for u, w, a in top if u != v and w != v))
    return ids, out, E


def trim(n, b):
    lines = [g for g in b.splitlines() if b" d " not in g]
    need(lines[-1].split()[1] == b"0", "expected empty clause")
    keep = {n + len(lines)}
    for i in range(len(lines) - 1, -1, -1):
        if n + 1 + i in keep:
            x, *xs = map(int, lines[i].split())
            need(x == n + 1 + i and xs[-1] == 0, "nonconsecutive")
            keep.update(k for k in xs[xs.index(0) + 1 : -1] if k > n)
    idx = {k: n + 1 + i for i, k in enumerate(sorted(keep))}
    res = []
    for i in sorted(keep):
        _, *xs = map(int, lines[i - n - 1].split())
        j = xs.index(0) + 1
        t = [idx[i]] + xs[:j] + [idx.get(k, k) for k in xs[j:]]
        res.append(" ".join(map(str, t)) + "\n")
    return "".join(res).encode("ascii")


def check(generate=False):
    ids, clauses, _ = obstacle()
    cnf = erase.dimacs(len(ids), clauses)
    need((len(ids), len(clauses)) == (17020, 235600), "wrong relaxation")
    name = "diagonal46"
    target = BASE / (name + ".lrat.xz")
    with tempfile.TemporaryDirectory() as tmp:
        q = Path(tmp) / name
        f = q.with_suffix(".cnf")
        l = q.with_suffix(".lrat")
        f.write_bytes(cnf)
        if generate:
            need(not target.exists(), "refuse to overwrite stored certificate")
            r = subprocess.run(
                [erase.sat_tool("cadical"), "-q", "--seed=1", "--lrat", "--no-binary", str(f), str(l)],
                capture_output=True,
                timeout=800,
            )
            need(r.returncode == 20 and b"UNSATISFIABLE" in r.stdout, "no refutation")
            # Remove all additions outside the dependency cone of the empty clause.
            need(cnf == f.read_bytes(), "changed CNF")
            target.write_bytes(lzma.compress(trim(len(clauses), l.read_bytes()), preset=6))
        l.write_bytes(lzma.decompress(target.read_bytes()))
        n = erase.rup(clauses, l)
        need(n > 0, "proof length")
        print(name, len(ids), len(clauses), n, flush=True, file=sys.stderr)
        r = subprocess.run(
            [erase.sat_tool("lean"), "--run", str(BASE.parent / "ChartLRAT.lean"), str(q)],
            cwd=tmp,
            capture_output=True,
            timeout=600,
        )
        ok = [s.split() for s in r.stdout.splitlines() if s.startswith(b"OK ")]
        need(
            not r.returncode
            and len(ok) == 1
            and int(ok[0][1]) == len(clauses)
            and int(ok[0][2]) == n > 0,
            "Lean LRAT " + (r.stdout + r.stderr).decode(errors="replace")[:500],
        )
        return dict(
            name=name,
            cnf=hashlib.sha256(cnf).hexdigest(),
            steps=n,
            variables=len(ids),
            clauses=len(clauses),
            checked=["Python RUP", "Lean LRAT"],
        )


if __name__ == "__main__":
    print(json.dumps(check("--generate" in sys.argv[1:]), indent=2))
