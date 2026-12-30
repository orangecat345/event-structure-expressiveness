"""Finite obstructions for the 263-cut base domain. The mixed registration
points are not in this lemma. Uses the common five-chart relation builder.
"""

import sys, subprocess, json, lzma, hashlib
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "两份两码"))
import overlap
from front import STAR, SAT, V, C, row, EDGES, TRIPLES, HIT, named, delete, combinations, sat_tool, need
import erase
from diagonal46 import trim

def overlay(keys=STAR):
    s = SAT()
    add = s.add
    var = s.var

    def ident(k, c):
        return tuple(sorted(named(x, k) for x in c))

    def edge(j, k, c):
        return var(("bond", j, ident(k, c)))

    for k in keys:

        def label(j, c):
            return var(("on", j, k, c))

        for j in [0]:
            for x in V:
                L = [label(j, c) for c in row[x]]
                add(*L)
                s.atmost(L, 1)
            for c in EDGES + TRIPLES:
                v = edge(j, k, c)
                add(-v, *(label(j, h) for h in HIT[c]))
                for h in HIT[c]:
                    add(-label(j, h), v)
                if len(c) == 2:
                    for i in range(4):
                        if c[0][i] and c[1][i]:
                            b = k if c[0][i] == c[1][i] else k ^ (1 << i)
                            add(-v, edge(j, b, delete(c, i)))
            for end in [0, -1]:
                L = []
                for x in V:
                    if not any(c[end] != x for c in row[x]):
                        continue
                    v = var()
                    for c in row[x]:
                        if c[end] == x:
                            add(-label(j, c), v)
                    L.append(v)
                s.atmost(L, 4)
    return s


def lifted(nonzero=True):
    s = overlap.anchor(overlay(), keys=STAR, colored=False)

    def label(c):
        return s.ids["on", 0, 0, c]

    L = []
    for x in V:
        if any(c[0] != x for c in row[x]):
            v = s.var(("witness", x))
            L.append(v)
            s.add(-v, *(label(c) for c in row[x] if c[0] == x))
    s.atmost([-v for v in L], len(L) - 4)
    if nonzero:
        s.add(
            *(
                -s.var(("bond", 0, tuple(sorted([named(x, 0), named(x, h)]))))
                for x in V
                for h in STAR
                if named(x, 0) != named(x, h)
            )
        )
    return s


def double():
    # A count-only partition of the 81 rows into at most 46 blocks.
    # Two different disjoint-support class pairs with identical observations
    # and a common centre are required.
    s = SAT()

    def cell(h):
        return s.var(("on", h))

    for x in V:
        q = [cell(h) for h in row[x]]
        s.add(*q)
        s.atmost(q, 1)
    for h in EDGES + TRIPLES:
        for j in range(4):
            w = delete(h, j)
            if len(w) > 1:
                s.add(-cell(h), *(cell(t) for t in HIT[w]))
    for end in (0, -1):
        extra = []
        for x in V:
            if all(h[end] == x for h in row[x]):
                continue
            e = s.var()
            extra.append(e)
            for h in row[x]:
                if h[end] == x:
                    s.add(-cell(h), e)
        s.atmost(extra, 5)

    def mask(h):
        return sum(1 << j for j in range(4) if any(x[j] for x in h))

    M = {h: mask(h) for h in C}

    def ok(h, k):
        return not M[h] & M[k] and tuple(sorted(h + k)) in M

    # Different neighbours may use different labels. Demand both at once.
    any_two = []
    for h in C:
        rel = [k for k in C if k != h and ok(h, k)]
        for p, q in combinations(rel, 2):
            if not set(p).isdisjoint(q):
                continue
            t = s.var()
            for g in (h, p, q):
                s.add(-t, cell(g))
            any_two.append(t)
    s.add(*any_two)
    return s


def threshold(s, L, n):
    pre = [s.var()]
    s.add(pre[0])
    for t in L:
        p = [pre[0]]
        for i in range(1, min(len(pre) + 1, n + 1)):
            b = s.var()
            p.append(b)
            alt = pre[i : i + 1]
            s.add(-b, *alt, t)
            s.add(-b, *alt, pre[i - 1])
        pre = p
    return pre[-1]


def degree(k=9):
    s = SAT()

    def cell(h):
        return s.var(("on", h))

    for x in V:
        q = [cell(h) for h in row[x]]
        s.add(*q)
        s.atmost(q, 1)
    for h in EDGES + TRIPLES:
        for j in range(4):
            w = delete(h, j)
            if len(w) > 1:
                s.add(-cell(h), *(cell(t) for t in HIT[w]))
    for end in (0, -1):
        extra = []
        for x in V:
            if all(h[end] == x for h in row[x]):
                continue
            e = s.var()
            extra.append(e)
            for h in row[x]:
                if h[end] == x:
                    s.add(-cell(h), e)
        s.atmost(extra, 4)
    # Missing a returns and receiving no enable or publication bit.
    cells = [cell(h) for h in C if all(not a and (d or b and c) for d, a, b, c in h)]
    s.add(threshold(s, cells, k))
    return s


def proof(s, key, generate=False):
    cnf = s.byte()
    N = len(s.F)
    leaf = BASE / (key + ".lrat.xz")
    with TemporaryDirectory() as tmp:
        q = Path(tmp) / key
        f = q.with_suffix(".cnf")
        l = q.with_suffix(".lrat")
        f.write_bytes(cnf)
        if generate:
            need(not leaf.exists(), "existing file")
            r = subprocess.run(
                [sat_tool("cadical"), "-q", "--seed=1", "--lrat", "--no-binary", str(f), str(l)],
                capture_output=True,
                timeout=600,
            )
            need(r.returncode == 20 and b"UNSATISFIABLE" in r.stdout, "unsuccessful")
            need(f.read_bytes() == cnf, "changed")
            leaf.write_bytes(lzma.compress(trim(N, l.read_bytes()), preset=6))
        l.write_bytes(lzma.decompress(leaf.read_bytes()))
        n = erase.rup(s.F, l)
        print(key, len(s.ids), N, n, file=sys.stderr, flush=True)
        r = subprocess.run(
            [sat_tool("lean"), "--run", str(BASE.parent / "ChartLRAT.lean"), str(q)],
            cwd=tmp,
            capture_output=True,
            timeout=600,
        )
        ok = [s.split() for s in r.stdout.splitlines() if s.startswith(b"OK ")]
        need(
            not r.returncode and len(ok) == 1 and int(ok[0][1]) == N and int(ok[0][2]) == n > 0,
            "Lean LRAT " + (r.stdout + r.stderr).decode(errors="replace")[:500],
        )
        return dict(
            name=key,
            cnf=hashlib.sha256(cnf).hexdigest(),
            steps=n,
            variables=len(s.ids),
            clauses=N,
            checked=["Python RUP", "Lean LRAT"],
        )


def all_proofs(generate=False):
    return [proof(fn(), fn.__name__, generate) for fn in (degree, double, lifted)]


if __name__ == "__main__":
    print(json.dumps(all_proofs("--generate" in sys.argv[1:]), indent=2))
