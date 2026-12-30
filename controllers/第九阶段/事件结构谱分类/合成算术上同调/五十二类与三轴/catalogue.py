"""Six minimum pure partitions up to a,b,c. Classify their possible
full mergers into a second, potentially name-dependent, partition."""

import sys, json, lzma, hashlib, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "两码与截面"))
sys.path.insert(1, str(BASE.parent / "三份两码"))
from front import SAT, V, C, row, HIT, delete, sat_tool, parse, name, need
from certificate import P, rotate, charts
from itertools import combinations
from collections import Counter
from diagonal46 import trim
import erase

TABLES = """
0000 0001 0002 0010 0011 0012 0020 0021/1200 0022/1201/2100 0100 0101/1000 0102/1001 0110/1002 0111/1010 0112/1011 0120/1012 0121/1020 0122/1021/2200 0200 0201/1100 0202/1101/2000 0210/1102/2001 0211/1110/2002 0212/1111/2010 0220/1112/2011 0221/1120/2012 0222/1121/2020 1022/2201 1122/2021 1202/2101 1210/2102 1211/2110 1212/2111 1220/2112 1221/2120 1222/2121 2022 2122 2202 2210 2211 2212 2220 2221 2222
0000 0001 0002 0010 0011/1000 0012/1001 0020 0021/1010 0022/1011/2000 0100 0101/1020 0102/1021/2010 0110/1002 0111/1100 0112/1101 0120/1012/2001 0121/1110/2002 0122/1111/2100 0200 0201/2020 0202/2021 0210/1102 0211/1200 0212/1201 0220/1112/2101 0221/1210/2102 0222/1211/2200 1022/2011 1120/2012 1121/2110 1122/2111 1202 1212/2201 1220/2112 1221/2210 1222/2211 2022 2120 2121 2122 2202 2212 2220 2221 2222
0000 0001 0002 0010 0011/1000 0012/1001 0020 0021/1010 0022/1011/2000 0100 0101/1020 0102/1021/2010 0110/1002 0111/1100 0112/1101/2020 0120/1012/2001 0121/1110/2002 0122/1111/2100 0200 0201/1120 0202/1121/2110 0210/1102 0211/1200 0212/1201/2120 0220/1112/2101 0221/1210/2102 0222/1211/2200 1022/2011 1122/2111 1202 1212/2201 1220 1221/2210 1222/2211 2012 2021 2022 2112 2121 2122 2202 2212 2220 2221 2222
0000 0001 0002 0010 0011/1000 0012/1001 0020 0021/1010 0022/1011/2000 0100 0101/1020 0102/1021/2010 0110/2002 0111/1100 0112/1101/2020 0120/2012 0121/1110 0122/1111/2100 0200 0201/1120 0202/1121/2110 0210/1002 0211/1200 0212/1201/2120 0220/1012/2001 0221/1210 0222/1211/2200 1022/2011 1102/2021 1112/2101 1122/2111 1202/2121 1212/2201 1220 1221/2210 1222/2211 2022 2102 2112 2122 2202 2212 2220 2221 2222
0000 0001 0002 0010 0011/1000 0012/1001 0020 0021/1010 0022/1011/2000 0100 0101/1020 0102/1021/2010 0110/2002 0111/1100 0112/1101/2020 0120/2012 0121/1110 0122/1111/2100 0200 0201/1120 0202/1121/2110 0210/2102 0211/1200 0212/1201/2120 0220/1002 0221/1210 0222/1211/2200 1012/2001 1022/2011 1102/2021 1112/2101 1122/2111 1202/2121 1212/2201 1220 1221/2210 1222/2211 2022 2112 2122 2202 2212 2220 2221 2222
0000 0001 0002 0010 0011/1000 0012/1001 0020 0021/1010 0022/1011/2000 0100 0101/1020 0102/1021/2010 0110/2002 0111/1100 0112/1101/2020 0120/2012 0121/1110 0122/1111/2100 0200 0201/1120 0202/1121/2110 0210/2102 0211/1200 0212/1201/2120 0220/2112 0221/1210 0222/1211/2200 1002 1012/2001 1022/2011 1102/2021 1112/2101 1122/2111 1202/2121 1212/2201 1220 1221/2210 1222/2211 2022 2122 2202 2212 2220 2221 2222
"""
REP = [tuple(map(parse, line.split())) for line in TABLES.strip().splitlines()]
COMPAT = set(C)


def orbit(h):
    return {tuple(sorted(rotate(x, p) for x in h)) for p in P}


def canon(h):
    return min(orbit(h))


def stable(h):
    need(
        len(h) == 45
        and set(h) <= COMPAT
        and sum(map(len, h)) == 81
        and {x for a in h for x in a} == set(V),
        "invalid table",
    )
    for a in h:
        for i in range(4):
            b = delete(a, i)
            need(not b or any(set(b) <= set(t) for t in h), "update")


def tables():
    need(len(REP) == 6 and all(h == canon(h) for h in REP), "normal forms")
    H = sorted(set.union(*(orbit(h) for h in REP)))
    need(len(H) == 33, "orbit count")
    for h in H:
        stable(h)
    return H


def exclude():
    s = SAT()
    cell = {h: s.var(("cell", h)) for h in C}
    for x in V:
        q = [cell[h] for h in row[x]]
        s.add(*q)
        s.atmost(q, 1)
    for h in C:
        for i in range(4):
            g = delete(h, i)
            if len(g) > 1:
                s.add(-cell[h], *(cell[b] for b in HIT[g]))
    for end in [0, -1]:
        extra = []
        for x in V:
            if all(h[end] == x for h in row[x]):
                continue
            w = s.var()
            for h in row[x]:
                if h[end] == x:
                    s.add(-cell[h], w)
            extra.append(w)
        need(len(extra) == 40, "endpoint count")
        s.atmost(extra, 4)
    for h in tables():
        s.add(*(-cell[a] for a in h))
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


def fits(*hs):
    return tuple(sorted(set().union(*hs))) in COMPAT


def closure(merges):
    """Produce necessary equations, per chart. Never saturate by a P label."""
    B = [{x} for x in V]

    def glue(d):
        if not d:
            return False
        touched = [x for x in B if x.intersection(d)]
        if len(touched) == 1:
            return False
        for x in touched:
            B.remove(x)
        B.append(set.union(*touched))
        return True

    for a, b in merges:
        glue(set(a + b))
    while True:
        changed = False
        for g in B.copy():
            for i in range(4):
                if glue(set(delete(tuple(g), i))):
                    changed = True
        if not changed:
            break
    return tuple(sorted(tuple(sorted(b)) for b in B if len(b) > 1))


def audit_matching(h, L):
    out = dict(pairs=[[name(x), name(y)] for x, y in L])
    D = {x: a for a in h for x in a}
    forced = closure(L)
    out["forced"] = list(map(name, forced))
    if not set(forced) <= COMPAT:
        out["bad"] = name(next(a for a in forced if a not in COMPAT))
        return out
    # A forced group joining two P labels that cannot meet any WHOLE
    # label compatibly costs an extra maximal face. Lower bound using
    # only groups pairwise incompatible already in the same chart.
    extra = [g for g in forced if len({D[x] for x in g}) >= 2 and not any(fits(g, a) for a in h)]
    out["witnesses"] = []
    for d in range(len(extra), 0, -1):
        found = next(
            (w for w in combinations(extra, d) if all(not fits(x, y) for x, y in combinations(w, 2))),
            None,
        )
        if found:
            out["witnesses"] = list(map(name, found))
            break
    out["min"] = 52 - len(L) + len(out["witnesses"])
    return out


def audit():
    data = []
    survivors = []
    for i, h in enumerate(REP):
        links = [(u, v) for u, v in combinations(h, 2) if fits(u, v)]
        need(not any(fits(*g) for g in combinations(h, 3)), "triple")
        choices = []
        for d in range(1, len(links) + 1):
            for L in combinations(links, d):
                if len(set(sum(L, ()))) != 2 * d:
                    continue
                need(d <= 2, "matching number")
                z = audit_matching(h, L)
                choices.append(z)
                if z.get("min", 100) <= 51:
                    survivors.append((i, z))
        data.append(dict(id=i, orbit=len(orbit(h)), edges=len(links), choices=choices))
    need(
        len(survivors) == 2 and all(i == 2 and len(z["pairs"]) == 1 for i, z in survivors),
        "survivor count",
    )
    need([z["pairs"][0] for _, z in survivors] == [["1202", "2121"], ["1220", "2112"]], "pair identity")
    h = REP[2]
    g = (1, 3, 2)
    need(
        set(rotate(a, g) for a in h) == set(h) and rotate(parse("1202/2121"), g) == parse("1220/2112"),
        "residual symmetry",
    )
    need(
        [x for x in survivors[0][1]["forced"] if not any(set(parse(x)) <= set(a) for a in h)]
        == ["1102/2021", "1202/2121"],
        "closure",
    )
    for a, b in [("1102/2021", ["2021"]), ("1202/2121", ["1202", "2121"])]:
        need([name(t) for t in h if fits(parse(a), t)] == b, "conflicting absorptions")
    return dict(forms=data, charts=charts(), surviving=survivors)


def named_tables():
    import planes
    from certificate import named

    checks = visits = 0
    G = {
        p: {k: q for k, q in ds.items() if not q[0] or not q[1]}
        for p, ds in planes.E.items()
        if not p[0] or not p[1]
    }
    need(len(G) == 263, "wrong domain")
    for h in tables():
        ids = {(0, named(x, k)): i for i, H in enumerate(h) for x in H for k in range(16)}
        ids.update({(i, 0): 44 + i for i in range(1, 8)})
        need(set(ids) == set(G) and set(ids.values()) == set(range(52)), "projection size")
        out = {}
        edge = {}
        for p, i in ids.items():
            reads = planes.flags(p), p[1] == 0
            need(out.setdefault(i, reads) == reads, "bad readout")
            for a, q in G[p].items():
                need(edge.setdefault((i, a), ids[q]) == ids[q], "bad action")
                checks += 1
        reached = {(0, 0)}
        todo = list(reached)
        while todo:
            p = todo.pop()
            for q in G[p].values():
                if q not in reached:
                    reached.add(q)
                    todo.append(q)
        need(reached == set(G), "unreachable")
        visits += len(reached)
    return dict(tables=33, legality=checks, visits=visits)


if __name__ == "__main__":
    print(
        json.dumps(
            dict(
                audit=audit(),
                positive=named_tables(),
                proof=proof(exclude(), "catalogue", "--generate" in sys.argv[1:]),
            ),
            indent=2,
        )
    )
