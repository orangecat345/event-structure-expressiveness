from lift import need


def choices(A):
    O = [{j for j, g in enumerate(A) if x in g} for x in range(256)]
    need(len(O[255]) == len(O[0]) == 1, "ambiguous entry")
    base = {}
    fs = {}
    for i, g in enumerate(A):
        for k in range(8):
            d = 1 << k
            W = [x ^ d for x in g if x & d]
            if not W:
                continue
            rhs = sorted(set.intersection(*(O[z] for z in W)))
            need(rhs, "no successor")
            if len(rhs) == 1:
                base[i, k] = rhs[0]
            else:
                fs[i, k] = rhs
    return O, base, fs


def clauses(A):
    O, base, fs = choices(A)
    req = []
    miss = []
    for x, o in enumerate(O[:-1]):
        for j in o:
            q = []
            hit = False
            for k in range(8):
                if x >> k & 1:
                    continue
                for i in O[x | 1 << k]:
                    if (i, k) in base and base[i, k] == j:
                        hit = True
                    if (i, k) in fs and j in fs[i, k]:
                        q.append((i, k, j))
            if not hit:
                req.append(tuple(q))
            if not (q or hit):
                miss.append((x, j))
    return req, miss


def reachable(A, d):
    O, base, fs = choices(A)
    out = {**base, **{k: d.get(k, w[0]) for k, w in fs.items()}}
    S = [set() for _ in O]
    S[-1] = O[255].copy()
    for y in reversed(range(256)):
        for j in S[y]:
            for k in range(8):
                if y >> k & 1:
                    S[y ^ (1 << k)].add(out[j, k])
    return all(x == y for x, y in zip(S, O))


def assignments(clauses, d):
    if not clauses:
        return d
    q = min(clauses, key=len)
    for a, b, c in q:
        n = [
            tuple((j, k, r) for j, k, r in z if (j, k) != (a, b)) for z in clauses if (a, b, c) not in z
        ]
        if () in n:
            continue
        ans = assignments(n, {**d, (a, b): c})
        if ans is not None:
            return ans
    return None
