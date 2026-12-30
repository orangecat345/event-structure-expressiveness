"""Three sharp overlays, including the 52 by 53 witness."""

from layout import *
from order import blocks

COMMON = """0011/1200 0012/1201/2100 0021/1210 0022/1211/2110
0101/1000 0102/1001 0110/1002 0111/1010 0112/1011/2200 0121/1020
0122/1021/2210 0201/1100 0202/1101/2000 0210/1102/2001 0211/1110/2002
0212/1111/2010 0222/1121/2020 1122/2021 1202/2101 1212/2111 1221/2120 1222/2121"""
SPLIT = ["0120/1012 0220/1112/2011 0221/1120/2012", "0221/1120 1012/2201 1022/2211 1112/2011"]


def middle(k):
    F = list(map(parse, (COMMON + " " + SPLIT[k]).split()))
    used = set().union(*F)
    return sorted(F + [(x,) for x in V if x not in used])


def sections(k):
    F = []
    for i in range(43):
        if i not in side or side[i] == k:
            F.append(G[i])
        else:
            for j, t in enumerate(chunks(i)):
                if j or i not in end:
                    F.append(tuple(x[1] for x in t))
    return sorted(F)


def lift(F):
    cells = [{(0, v) for v in c} for c in F] + [{(i, (0,) * 4)} for i in range(1, 8)]
    for j in range(3):
        for t in range(2):
            r = tuple(t if u == 3 - j else 2 for u in range(4))
            (h,) = [c for c in cells if (0, r) in c]
            h.add(point(mixed(j, 2 * t + 1)))
    own = {v: i for i, c in enumerate(cells) for v in c}
    need(len(own) == len(domain) == sum(map(len, cells)), "not a partition")
    part = {x: own[point(x)] for x in ALL}
    need(len(set(part.values())) == len(cells), "unrepresented")
    out = {}
    delta = {}
    for x, t in part.items():
        need(out.setdefault(t, flags(x)) == flags(x), "ambiguous output")
        for a, z in E[x].items():
            need(delta.setdefault((t, a), part[z]) == part[z], "incoherent transition")
    return [frozenset(x for x in ALL if part[x] == i) for i in range(len(cells))]


def test():
    U = lift(blocks(45))
    ans = []
    for A, B in [(U, U), (lift(middle(0)), lift(middle(1))), (lift(sections(0)), lift(sections(1)))]:
        L = set(A + B)
        H = {s for s in L if not any(s < t for t in L)}
        need(len(H) == 50 + (len(A) == 52) + (len(B) == 52), "price")
        ans.append(
            dict(
                p=len(A),
                q=len(B),
                faces=len(H),
                missed=[len(H - set(A)), len(H - set(B))],
                shared=len(set(A) & set(B)),
                multiple=sum(sum(x in c for c in H) > 1 for x in ALL),
            )
        )
    return ans
