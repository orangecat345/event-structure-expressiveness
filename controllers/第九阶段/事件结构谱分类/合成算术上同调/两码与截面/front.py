"""Local facets of a synchronous support family. Count order d,a,b,c."""

from pathlib import Path
import json, sys
from itertools import product, combinations
from collections import Counter, defaultdict

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "回程与记忆"))
from certificate import V, C, pairs, tri, name, parse, named, agrees, delete, row, dec, need
from cycle import patterns

sys.path.insert(1, str(BASE.parent))
from erase import dimacs, sat_tool

STAR = (0, 1, 2, 4, 8)
HIT = defaultdict(list)
ID = {v: i for i, v in enumerate(C)}
for g in C:
    for n in range(1, len(g) + 1):
        for h in combinations(g, n):
            HIT[h].append(g)
TRIPLES = sorted(tri)
EDGES = sorted(pairs)


class SAT:
    def __init__(self):
        self.ids = {}
        self.F = []

    def var(self, args=None):
        return self.ids.setdefault(args if args is not None else -len(self.ids), len(self.ids) + 1)

    def add(self, *xs):
        self.F.append(xs)

    def atmost(self, v, m):
        if len(v) <= m:
            return
        if m == 0:
            for t in v:
                self.add(-t)
        elif m == 1 and len(v) < 7:
            for a, b in combinations(v, 2):
                self.add(-a, -b)
        else:
            self.count(v, m)

    def count(self, v, m):
        r = []
        for t in v:
            if len(r) == m:
                self.add(-t, -r[-1])
            s = [self.var() for _ in range(min(m, len(r) + 1))]
            self.add(-t, s[0])
            for i, x in enumerate(r):
                self.add(-x, s[i])
                if i + 1 < m:
                    self.add(-x, -t, s[i + 1])
            r = s
        return r

    def byte(self):
        return dimacs(len(self.ids), self.F)
