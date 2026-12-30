"""The sparse same-context bond relaxation for excluding the absence of a fork."""

from front import *


def formula(keys=STAR, extra_cap=3):
    s = SAT()

    def edge(k, x, y):
        return s.var(("co", tuple(sorted((named(x, k), named(y, k))))))

    nbr = {x: sorted(b if a == x else a for a, b in EDGES if x in (a, b)) for x in V}
    for k in keys:
        E = {(x, y): edge(k, x, y) for x, y in EDGES}
        E.update({(y, x): E[x, y] for x, y in EDGES})
        missing = [[], []]
        for x in V:
            for j in range(3):
                s.atmost([E[x, y] for y in nbr[x] if y[0] == j], 1)
            for side in range(2):
                block = [E[x, y] for y in nbr[x] if (x[0] > y[0]) == bool(side)]
                if block:
                    a = s.var()
                    s.add(*block, a)
                    missing[side].append(a)
            extra = None
            for y, z in combinations(nbr[x], 2):
                if y[0] == z[0]:
                    continue
                a, b = E[x, y], E[x, z]
                if (y, z) not in E:
                    s.add(-a, -b)
                else:
                    if extra is None:
                        extra = s.var()
                        if x[0] != 2:
                            missing[1].append(extra)
                        if x[0] != 0:
                            missing[0].append(extra)
                    s.add(-a, -b, E[y, z], extra)
        for L in missing:
            s.atmost(L, extra_cap)
        for x, y in EDGES:
            for i, (a, b) in enumerate(zip(x, y)):
                if a and b:
                    l = k if a == b else k ^ (1 << i)
                    s.add(-E[x, y], edge(l, dec(x, i), dec(y, i)))
    return s


def check(s):
    """Recreate the deletion implications directly from the physical masks.
    Test the same construction at cap 4 using an actual 45-class partition.
    """
    from order import blocks
    from cycle import vec
    import hashlib

    pos = {x: i for i, c in enumerate(blocks(45)) for x in c}
    need(len(pos) == 81 and len(set(pos.values())) == 45, "positive control")
    ids = {pair: t for z, t in s.ids.items() if isinstance(z, tuple) for pair in [z[1]]}
    derived = Counter()
    for k in STAR:
        f = [named(x, k) for x in V]
        for x, y in combinations(f, 2):
            if not agrees(x, y):
                continue
            src = ids[tuple(sorted((x, y)))]
            for i in range(4):
                options = [1 << j for j in (2 * i, 2 * i + 1) if (x & y) & (1 << j)]
                if not options:
                    continue
                # If both have both names, keep the chosen survivor.
                bit = options[0] if len(options) == 1 else options[1 - ((k >> i) & 1)]
                v = tuple(sorted((x ^ bit, y ^ bit)))
                need(v in ids and agrees(*v), "wrong name")
                derived[-src, ids[v]] += 1
    cuts = set(ids.values())
    direct = Counter(c for c in s.F if len(c) == 2 and -c[0] in cuts and c[1] in cuts)
    need(direct == derived, "deletion implications")

    def horn(h):
        T = {
            i
            for z, i in h.ids.items()
            if isinstance(z, tuple) and pos[vec(z[1][0])] == pos[vec(z[1][1])]
        }
        W = {i for z, i in h.ids.items() if not isinstance(z, tuple)}
        while True:
            old = len(T)
            for clause in h.F:
                if any(t in T or (t < 0 and -t not in T) for t in clause):
                    continue
                changes = [t for t in clause if t in W]
                if not changes:
                    return False
                need(len(changes) == 1, "auxiliary clause not Horn after fixing the physical relation")
                T.add(changes[0])
            if len(T) == old:
                return True

    need(horn(formula(extra_cap=4)) and not horn(s), "expected a positive and a negative control")
    b = hashlib.sha256(s.byte()).hexdigest()
    need(
        (len(s.ids), len(s.F)) == (9955, 49430)
        and b == "17882c36e7fa543ebc91610da17454e6c4778382f6ba9817c48564563f664bda",
        "input mismatch",
    )
    return dict(
        relation_variables=len(cuts),
        deletions=sum(derived.values()),
        distinct_deletions=len(derived),
        check45="SAT",
        check44_same_table="rejected",
        cnf=b,
    )
