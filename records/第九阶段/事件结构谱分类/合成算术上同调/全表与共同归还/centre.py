"""Centre-chart relaxation for covers of all maximal labels. Replaying
a certificate never needs pycosat or the SAT solver used for discovery."""

import sys, subprocess, lzma, json, hashlib
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "五十二类与三轴"))
import catalogue as cat
from front import SAT, C, V, row, HIT, agrees, named, name, parse, need, sat_tool, delete
from certificate import P, rotate
from diagonal46 import trim
from collections import Counter
from itertools import combinations, product
import erase

OCC = {h: tuple(named(x, 0) for x in h) for h in C}
W = set(named(x, 0) for x in V)
Z = set(range(256))


def targets(h):
    for d in range(1, 256):
        z = tuple(x ^ d for x in h if x & d == d)
        if len(z) >= 2:
            yield z


def lift(h, z):
    r = OCC[h]
    return all(x in r if x in W else all(agrees(x, y) for y in r) for x in z)


EXT = {h: {x for x in Z if lift(h, [x])} for h in C}
STORE = {x: {h for h in C if x in EXT[h]} for x in Z}


def options(z):
    return set.intersection(*(STORE[x] for x in z))


class Exact(SAT):
    def lor(self, L):
        if len(L) == 1:
            return L[0]
        v = self.var()
        for x in L:
            self.add(-x, v)
        self.add(-v, *L)
        return v

    def count(self, v, m):
        r = []
        for t in v:
            if len(r) == m:
                self.add(-t, -r[-1])
            q = [self.var() for i in range(min(m, len(r) + 1))]
            self.add(-t, q[0])
            for i, x in enumerate(r):
                self.add(-x, q[i])
                if i + 1 < m:
                    self.add(-x, -t, q[i + 1])
            for i, x in enumerate(q):
                a = r[i : i + 1]
                self.add(-x, *a, t)
                if i:
                    self.add(-x, *a, r[i - 1])
            r = q
        return r


def countonly(m=45, cover=False):
    s = Exact()
    cell = {h: s.var(h) for h in C}
    for x in V:
        L = [cell[h] for h in row[x]]
        s.add(*L)
        s.atmost(L, 2 if cover else 1)
    for h in C:
        if cover:
            for k in HIT[h]:
                if h != k:
                    s.add(-cell[h], -cell[k])
        for z in targets(OCC[h]):
            s.add(-cell[h], *(cell[t] for t in sorted(options(z))))
    for end in [0, -1]:
        fixed = 0
        extras = []
        for x in V:
            L = [cell[h] for h in row[x] if h[end] == x]
            if not L:
                continue
            v = [s.lor(L)] if not cover else s.count(L, 2)
            if len(L) == len(row[x]):
                v = v[1:]
                fixed += 1
            extras += v
        need(fixed == 41, "fixed ends")
        s.atmost(extras, m - 41)
    for x in sorted(Z - W):
        s.add(*(cell[h] for h in sorted(STORE[x])))
    return s, cell


def records():
    return [
        tuple(map(parse, h.split()))
        for h in (BASE / "charts.txt").read_text(encoding="ascii").strip().splitlines()
    ]


def discover():
    import pycosat

    s, L = countonly(44, True)
    D = Counter()
    for i, a in enumerate(pycosat.itersolve(s.F)):
        H = tuple(h for h in C if a[L[h] - 1] > 0)
        D[cat.canon(H)] += 1
        if i % 500 == 0:
            print(i, len(D), flush=True)
    need(len(D) > 0 and all(v == len(cat.orbit(h)) for h, v in D.items()), "incomplete orbits")
    leaf = BASE / "charts.txt"
    need(not leaf.exists(), "refuse overwrite")
    leaf.write_bytes("".join(" ".join(map(name, h)) + "\n" for h in sorted(D)).encode("ascii"))
    print("orbits", len(D), "charts", sum(D.values()))


def exclude():
    s, L = countonly(44, True)
    for h in records():
        for H in sorted(cat.orbit(h)):
            # These are covers, not partitions; block a full assignment.
            # Above 44 nothing can extend a recorded 44-block family.
            if len(H) == 44:
                s.add(*(-L[b] for b in H))
            else:
                s.add(*(-L[b] if b in H else L[b] for b in C))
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


if __name__ == "__main__":
    if "--discover" in sys.argv[1:]:
        discover()
    else:
        print(proof(exclude(), "centre", "--generate" in sys.argv[1:]))
