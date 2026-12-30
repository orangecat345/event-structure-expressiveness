"""Named returns which determine colors in two deterministic sections."""

from front import *

allG = patterns()
G = allG[0]
base = set(g for f in G for n in range(1, len(f) + 1) for g in combinations(f, n))
split = {x for x in V if sum(x in f for f in G) == 2}


def tree(g):
    r = [g]
    seen = set()
    for c in r:
        if c in seen:
            continue
        seen.add(c)
        for i in range(4):
            t = delete(c, i)
            if len(t) > 1:
                r.append(t)
    return seen


def terminal(c):
    return any(x in split for x in c)


def direct(g):
    return [c for c in tree(g) if terminal(c)]


Active = [g for g in G if direct(g)]
Pre = [g for g in Active if not terminal(g)]
Term = [g for g in Active if terminal(g)]
Passive = [g for g in G if g not in Active]


def join(a, b):
    return tuple(sorted(set(a) | set(b)))


neigh = {g: [h for h in HIT[g] if len(h) > len(g)] for g in G}


def activation(c):
    return set(f for x in c for f in G if x in f)


Potential = [g for g in C if len(g) > 1 and g not in base and not any(x in split for x in g)]


def phys(g, k):
    return tuple(sorted(named(x, k) for x in g))


def reach(S):
    todo = [S]
    seen = set()
    for z in todo:
        if z in seen:
            continue
        seen.add(z)
        for i in range(8):
            l = tuple(x ^ (1 << i) for x in z if x >> i & 1)
            if len(l) > 1:
                todo.append(tuple(sorted(l)))
    return seen


def coloring():
    term = {phys(t, k): name(t) for t in Term for k in range(16)}
    forced = {phys(g, k): name(g) for g in Active for k in range(16)}
    sig = defaultdict(list)
    for a in forced:
        for x in reach(a):
            if x in term:
                sig[a].append((x, 0))
        need(sig[a], "missing terminal direction")
    for a, b in combinations(term, 2):
        z = set(a) & set(b)
        if z and not agrees(next(iter(set(a) - z)), next(iter(set(b) - z))):
            sig[a].append((b, 1))
    for a, bits in list(sig.items()):
        for b, d in bits[:]:
            if (a, d) not in sig[b]:
                sig[b].append((a, d))
    colors = {}
    cc = []
    for a in sorted(forced):
        if a in colors:
            continue
        colors[a] = 0
        todo = [a]
        for z in todo:
            for t, m in sig[z]:
                if t not in colors:
                    colors[t] = colors[z] ^ m
                    todo.append(t)
                else:
                    need(colors[t] == colors[z] ^ m, "incoherent labels")
        cc.append(todo)
    return forced, colors, cc


def paths(g):
    # For each (g, destination) produce one common subword. It may
    # discard vertices for which a particular named action is illegal.
    todo = [(g, ())]
    seen = set()
    for h, w in todo:
        if h in seen:
            continue
        seen.add(h)
        if terminal(h):
            need(h in Term, "terminal edge was not a complete block")
            yield h, w
        for j in range(4):
            t = delete(h, j)
            if len(t) > 1:
                todo.append((t, w + (j,)))


def route(g, w, k):
    a = phys(g, k)
    word = []
    for i in w:
        j = 2 * i + (k >> i & 1)
        b = 1 << j
        a = tuple(sorted(x ^ b for x in a if x & b))
        need(len(a) > 1, "path not common")
        word.append(j)
        k ^= 1 << i
    return k, a, word


def named_paths():
    need((len(G), len(Term), len(Pre), len(Passive)) == (43, 4, 6, 33), "block counts")
    signs = {"0210/1102": "A0", "1102/2021": "A1", "0201/1120": "B0", "1120/2012": "B1"}
    need({name(c) for c in Term} == set(signs), "terminal list")
    sources = {
        "0220/1112/2101": ["A0"],
        "0221/1210/2102": ["A0"],
        "0202/1121/2110": ["B0"],
        "0212/1201/2120": ["B0"],
        "1202/2121": ["A1", "B0"],
        "1220/2112": ["A0", "B1"],
    }
    actual = {}
    checks = 0
    separation = 0
    labels = defaultdict(set)
    for x in split:
        lo, hi = sorted(next(y for y in g if y != x) for g in G if x in g)
        need(lo[0] == 0 and hi[0] == 2, "bad partners")
        for k, j in product(range(16), repeat=2):
            if named(x, k) == named(x, j):
                need(not agrees(named(lo, k), named(hi, j)), "same named point, compatible partners")
                separation += 1
    for g in Active:
        urls = []
        dests = []
        for h, w in paths(g):
            (x,) = set(h) & split
            counts = Counter()
            ks = []
            words = []
            for k in range(16):
                l, a, v = route(g, w, k)
                need(a == phys(h, l), "wrong physical endpoint")
                counts[named(x, l)] += 1
                ks.append(l)
                words.append(v)
                labels[name((x,))].add(named(x, l))
                checks += 1
            need(
                sorted(ks) == list(range(16))
                and len(set(counts.values())) == 1
                and set(counts) == {named(x, k) for k in range(16)},
                "biased endpoint",
            )
            urls.append(
                dict(target=name(h), bits=ks[0], actions=words[0], marginal=sorted(counts.items()))
            )
            dests.append(signs[name(h)])
        need(sorted(dests) == sources.get(name(g), [signs.get(name(g))]), "route list")
        actual[name(g)] = urls
    # Independently walk all legal returns on masks; this also checks
    # the consistency of all sign equations used in taking averages.
    f, col, cc = coloring()
    order = {x: i for i, T in enumerate(cc) for x in T}
    need(len(f) == 112 and [len(T) for T in cc] == [28] * 4, "color components")
    choices = []
    for phase in range(1 << len(cc)):

        def side(g, k):
            x = phys(g, k)
            return col[x] ^ (phase >> order[x] & 1)

        count = []
        for k in range(16):
            for x in split:
                need(sum(side(g, k) for g in Term if x in g) == 1, "terminal orientation")
            count.append(sum(side(g, k) for g in Pre))
        need(sum(count) == 48, "predecessor average")
        choices.append(count)
    return dict(
        routes=actual,
        named_checks=checks,
        partner_tests=separation,
        colors=len(f),
        components=list(map(len, cc)),
        targets={k: sorted(v) for k, v in labels.items()},
        choices=choices,
    )


if __name__ == "__main__":
    print(json.dumps(named_paths(), indent=2))
