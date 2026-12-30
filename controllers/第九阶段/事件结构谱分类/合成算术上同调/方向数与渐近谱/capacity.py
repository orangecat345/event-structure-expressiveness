"""Exact translation price for sums of small-alphabet powers.
P[d] counts source summands demanding h**d units. Q[e] counts target
summands supplying h**e units. One target tag can serve at most one source.
All integer calculations use Python integers, not a continuous relaxation."""

from itertools import product
from functools import lru_cache
from collections import Counter
from argparse import ArgumentParser
import json


def need(ok, why):
    if not ok:
        raise AssertionError(why)


def ceildiv(a, b):
    return -(-a // b)


def levels(P):
    return [i for i, v in enumerate(P) for _ in range(v)]


def add(P, Q):
    return tuple(a + b for a, b in pad(P, Q))


def pad(P, Q):
    r = max(len(P), len(Q))
    return list(zip(tuple(P) + (0,) * (r - len(P)), tuple(Q) + (0,) * (r - len(Q))))


def times(P, Q):
    if not P or not Q:
        return ()
    c = [0] * (len(P) + len(Q) - 1)
    for i, x in enumerate(P):
        if x:
            for j, y in enumerate(Q):
                c[i + j] += x * y
    return tuple(c)


def power(P, n):
    need(n >= 0, "negative exponent")
    R = (1,)
    P = tuple(P)
    while n:
        if n % 2:
            R = times(R, P)
        n //= 2
        if n:
            P = times(P, P)
    return R


def binomial(c, a, n):
    need(c >= 0 and a >= 1 and n >= 0, "binomial")
    R = [0] * (a * n + 1)
    if c == 0:
        R[-1] = 1
    else:
        x = c**n
        for j in range(n + 1):
            R[a * j] = x
            x = x * (n - j) // ((j + 1) * c)
    return tuple(R)


def evaluate(P, z):
    return sum(t * z**i for i, t in enumerate(P))


def carry(P, Q, h, t=1, dual=False):
    """Residual target minus demand. Excess moves down as single labels.
    Every unit of deficit, moved down a level, costs h further labels."""
    need(h >= 2 and t >= 0, "capacity")
    data = pad(P, Q)
    x = 0
    choices = []
    for i in reversed(range(len(data))):
        a, b = data[i]
        x += b * t - a
        if i:
            u = h if x < 0 else 1
            x *= u
            if dual:
                choices.append(u)
    if not dual:
        return x
    w = [1]
    for u in reversed(choices):
        w.append(w[-1] * u)
    need(sum(z * (t * b - a) for z, (a, b) in zip(w, data)) == x, "dual evaluation")
    return x, w[: len(data)]


def tags(P, Q, h):
    need(all(isinstance(i, int) and i >= 0 for i in (*P, *Q)) and any(Q), "input multiplicities")
    if not any(P):
        return 0
    lower = max(ceildiv(sum(P), sum(Q)), ceildiv(evaluate(P, h), evaluate(Q, h)), 1)
    upper = lower
    while carry(P, Q, h, upper) < 0:
        upper *= 2
    while lower < upper:
        a = (lower + upper) // 2
        if carry(P, Q, h, a) < 0:
            lower = a + 1
        else:
            upper = a
    return upper


def optimal(P, Q, h, scheduled=False):
    t = tags(P, Q, h)
    v, w = carry(P, Q, h, t, True)
    need(v >= 0, "no construction")
    U = []
    if t:
        low, U = carry(P, Q, h, t - 1, True)
        need(low < 0, "missing strict dual")
    r = dict(tags=t, dual=U, slack=v)
    if scheduled:
        r["plan"] = allocate(P, Q, h, t)
    return r


def allocate(P, Q, h, t):
    """Construct a prefix partition. Input and target tags within each
    exponent are numbered from zero. Offset is measured in h-ary cells."""
    S = sorted(levels(P), reverse=True)
    D = sorted(levels([v * t for v in Q]), reverse=True)
    plan = []
    pos = 0
    src = Counter()
    dest = Counter()
    for d in S:
        a = h**d
        start = 0
        while start < a:
            need(pos < len(D), "unfilled demand")
            e = D[pos]
            w = h ** min(d, e)
            need(start % w == 0 and start + w <= a, "unaligned")
            plan.append([d, src[d], start, e, dest[e]])
            dest[e] += 1
            pos += 1
            start += w
        src[d] += 1
    return plan


def check_plan(P, Q, h, t, L):
    taken = set()
    A = Counter()
    for d, s, p, e, j in L:
        need(
            0 <= d < len(P) and 0 <= s < P[d] and 0 <= e < len(Q) and 0 <= j < Q[e] * t, "unknown label"
        )
        need((e, j) not in taken, "double use")
        size = h ** min(d, e)
        need(p == A[d, s] and p % size == 0 and p + size <= h**d, "partition")
        taken.add((e, j))
        A[d, s] += size
    need(all(A[d, s] == h**d for d, v in enumerate(P) for s in range(v)), "incomplete partition")
    return True


def assignment(P, Q, h, t):
    """Brute assignment of each physical target tag, no carry recurrence."""
    a = tuple(sorted((h**d for d in levels(P)), reverse=True))
    b = tuple(h**d for d in reversed(levels(tuple(t * x for x in Q))))

    @lru_cache(None)
    def go(i, L):
        if not any(L):
            return True
        if i == len(b) or sum(L) > sum(b[i:]):
            return False
        for j, x in enumerate(L):
            if not x or j and L[j - 1] == x:
                continue
            z = list(L)
            z[j] = max(x - b[i], 0)
            if go(i + 1, tuple(sorted(z, reverse=True))):
                return True
        return False

    return go(0, a)


def exhaustive():
    n = 0
    s = 0
    for h in (2, 3):
        S = [v for v in product(range(3), repeat=4) if 0 < sum(v) <= 4]
        for P, Q in product(S, repeat=2):
            q = optimal(P, Q, h)
            n += 1
            for t in range(1, 4):
                D = carry(P, Q, h, t)

                def cost(T):
                    w = 1
                    y = 0
                    for j, v in enumerate(T):
                        y += w * (Q[j] * t - P[j])
                        w *= v
                    return y

                need(min(cost(z + (1,)) for z in product([1, h], repeat=3)) == D, "dual family")
                need(assignment(P, Q, h, t) == (D >= 0) == (q["tags"] <= t), "assignment")
                if D >= 0:
                    check_plan(P, Q, h, t, allocate(P, Q, h, t))
                s += 1
    return dict(prices=n, compared=s)


def family(k, a, N):
    need(k >= 2 and a >= 2 and N >= 1, "k,a,N must be at least 2,2,1")
    b = 2 * a - 1
    P = binomial(1, b, N)
    Q = binomial(1, a, N)
    t = ceildiv((1 + k**b) ** N, (1 + k**a) ** N)
    need(carry(P, Q, k, t) >= 0 and carry(P, Q, k, t - 1) < 0, "mass optimum")
    return P, Q, t


def sqrt_cost(n):
    P = [0] * (n + 1)
    P[n] = 4**n
    Q = binomial(4, 2, n)
    need(sum(Q) == 5**n, "size")
    u = 0
    for i, c in enumerate(Q[:n][::-1]):
        u = 3 * u + c
    u += 3**n * sum(Q[n:])
    t = ceildiv(12**n, u)
    need(carry(P, Q, 3, t) >= 0 and carry(P, Q, 3, t - 1) < 0, "threshold optimality")
    return t


def samples():
    out = []
    for k, a in product((2, 3, 5), (2, 3, 4)):
        checks = []
        for n in range(1, 81):
            P, Q, t = family(k, a, n)
            if t * sum(Q) <= 100000:
                check_plan(P, Q, k, t, allocate(P, Q, k, t))
            if n in (1, 2, 3, 4, 8, 16, 32, 64, 80):
                checks.append([n, t])
        out.append(dict(k=k, a=a, series=checks))
    S = [(n, sqrt_cost(n)) for n in list(range(1, 51)) + [99, 100, 999, 1000, 9999, 10000]]
    return dict(cases=out, sqrt=S)


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("--k", type=int, default=2)
    a.add_argument("--a", type=int, default=2)
    a.add_argument("--copies", type=int, default=3)
    a.add_argument(
        "--plan", action="store_true", help="include the explicit, exponentially long allocation"
    )
    a.add_argument("--sqrt", action="store_true", help="compute the example with square-root overhead")
    o = a.parse_args()
    if o.copies <= 0:
        a.error("positive copy count required")
    if o.sqrt:
        print(json.dumps(dict(copies=o.copies, tags=sqrt_cost(o.copies))))
    else:
        P, Q, t = family(o.k, o.a, o.copies)
        w = optimal(P, Q, o.k, o.plan)
        if o.plan:
            check_plan(P, Q, o.k, t, w["plan"])
        print(json.dumps(w))
