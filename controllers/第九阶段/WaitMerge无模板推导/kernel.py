"""Anonymous finite transition system. The only input is a rectangular integer matrix.
Row 0 is initial. -1 indicates an unavailable action. No cell or protocol library.
"""
from itertools import combinations
from collections import deque
import json
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def prepare(g):
    size, arity = len(g), len(g[0])
    require(size > 0 and arity > 0 and all(len(r) == arity for r in g), 'rectangular')
    seen, todo, edges, actions = {0}, deque([0]), [], set()
    while todo:
        u = todo.popleft()
        for a, v in enumerate(g[u]):
            require(type(v) is int and -1 <= v < size, 'bad target')
            if v == -1:
                continue
            edges.append((u,a,v))
            actions.add(a)
            if v not in seen:
                seen.add(v)
                todo.append(v)
    require(len(seen) == size and len(actions) == arity, 'unreachable state or unused label')
    return edges


def regions(g, edges):
    """All nonconstant 0/1 markings with uniform integer action differences.
    BFS order ensures source is assigned when inspecting an edge. No recursion per edge.
    """
    def walk(start, mark, inc):
        for j in range(start, len(edges)):
            u,a,v = edges[j]
            x = mark[u]
            if inc[a] is None:
                for y in (0,1):
                    if mark[v] in (None,y):
                        m,d = mark.copy(),inc.copy()
                        m[v],d[a] = y,y-x
                        yield from walk(j+1,m,d)
                return
            y = x + inc[a]
            if y not in (0,1) or mark[v] not in (None,y):
                return
            mark[v] = y
        if any(mark):
            yield tuple(inc),tuple(mark)
    return sorted(walk(0,[0]+[None]*(len(g)-1),[None]*len(g[0])))


def minimal_sets(masks, count):
    """All smallest hitting sets. Supersets of an existing constraint are redundant."""
    narrow = []
    for m in sorted(set(masks),key=lambda i:(i.bit_count(),i)):
        if not m:
            return []
        if not any(k & m == k for k in narrow):
            narrow.append(m)
    best, solutions = count+1,set()
    def visit(rest, bits):
        nonlocal best
        k = bits.bit_count()
        if not rest:
            if k < best:
                best = k
                solutions.clear()
            if k == best:
                solutions.add(tuple(i for i in range(count) if bits >> i & 1))
        elif k < best:
            choice = rest[0]
            while choice:
                b = choice & -choice
                choice -= b
                visit([m for m in rest if not m & b], bits | b)
    visit(narrow,0)
    return sorted(solutions)


def solve(g):
    edges = prepare(g)
    reg = regions(g,edges)
    z = [sum(row[u]<<i for i,(_,row) in enumerate(reg)) for u in range(len(g))]
    requirements = {x ^ y for x,y in combinations(z,2)}
    enable = []
    for a in range(len(g[0])):
        yes = [z[u] for u,r in enumerate(g) if r[a] != -1]
        same = (1 << len(reg))-1
        for y in yes:
            same &= ~(yes[0]^y)
        bad = [(z[u]^yes[0]) & same for u,r in enumerate(g) if r[a] == -1]
        requirements.update(bad)
        enable.append({'constants':[[i,yes[0]>>i&1] for i in range(len(reg)) if same>>i&1],
                       'minimum_tests':minimal_sets(bad,len(reg))})
    squares = []
    for a,b in combinations(range(len(g[0])),2):
        co = [(r[a],r[b]) for r in g if min(r[a],r[b]) >= 0]
        if co:
            squares.append([a,b,len(co),sum(g[x][b] >= 0 and g[x][b] == g[y][a] for x,y in co)])
    return dict(states=len(g),edges=len(edges),deltas=[d for d,_ in reg],
                codes=z,smallest_bases=minimal_sets(requirements,len(reg)),guards=enable,
                square_counts=squares)


if __name__ == '__main__':
    json.dump(solve(json.load(sys.stdin)),sys.stdout,separators=(',',':'))

