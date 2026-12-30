"""Noisy diagnoses of the eight retained two-code pairings.
Python 3.10+. Queries reveal a pairing bit, never a state number or a physical signal.
"""

from itertools import product
from collections import Counter
from argparse import ArgumentParser
import json

BITS = (0, 1)
SLOTS = (0, 1, 2, 3)
PIVOTS = (53, 54, 57, 58, 197, 198, 201, 202)


def need(b, why):
    if not b:
        raise ValueError(why)


def base(x):
    return int(x >= 197)


def factor(x):
    return base(x) ^ int(x & 8 == 0)


CELLS = tuple(
    tuple((x, y) for x, y in product(PIVOTS, repeat=2) if 2 * factor(x) + factor(y) == j) for j in SLOTS
)
PARA = list(product(BITS, repeat=3))


# p, q mark name-sensitive pairings. b is the global edge sign.
def vector(p, q, b):
    return tuple(b ^ (p * (i // 2)) ^ (q * (i % 2)) for i in SLOTS)


WORDS = {vector(*c): c for c in PARA}
EVEN = tuple(WORDS)
TEST = tuple(vector(p, q, 0) for p, q in ((0, 0), (1, 1), (1, 0), (0, 1)))
EMPTY = ((0, 0),) * 4  # (count, number of normalized one responses)


def costs(p, q, masks):
    j, k = (2 * n.bit_count() for n in masks)
    return (50 + 12 * p + j) * (50 + 12 * q + k) + (78, 120, 40)[p + q]


def price_mode(goal, masks):
    need(
        len(masks) == 2 and all(isinstance(t, int) and 0 <= t < 8 for t in masks), "invalid report mask"
    )
    u, v = (t.bit_count() for t in masks)
    if goal == "bits":
        return "none" if u + v < 2 else "one"
    if goal == "codes":
        return "sum" if u == v else "slope"
    need(goal == "table", "bad goal")
    return "table"


def target(w, mode):
    p, q, b = WORDS[w]
    return {"table": (p, q, b), "slope": (p, q), "sum": p + q, "one": p * q, "none": 0}[mode]


def bound(e, m, mode, adaptive=True):
    need(e >= 0 and m >= 1, "invalid error budget or capacity")
    if mode == "none":
        return 0
    if m <= e:
        return None
    if not adaptive or mode in ("table", "slope"):
        return 4 * e + 3
    if mode == "sum":
        return 3 * e + 3 + max(0, 2 * e - m)
    need(mode == "one", "unknown objective")
    return max(3 * e + 3 - (e % 2), 6 * e + 3 - 2 * m)


def plus(h, j, x):
    n, r = h[j]
    return h[:j] + ((n + 1, r + x),) + h[j + 1 :]


def gaps(h, w):
    return tuple(n - r if u else r for (n, r), u in zip(h, w))


def live(h, e):
    return tuple(w for w in EVEN if sum(gaps(h, w)) <= e)


def scores(h):
    return tuple(sum((n - 2 * r) * (1 - 2 * v) for (n, r), v in zip(h, w)) for w in TEST)


def potential(h):
    a, b, c, d = map(abs, scores(h))
    return a + b + max(c, d)


def prefix(h, quotas):
    return next((i for i in SLOTS if h[i][0] < quotas[i]), None)


def test_one(h, W, e, m):
    quota = ((e + 1) // 2,) + (e // 2 + 1,) * 3
    i = prefix(h, quota)
    if i is not None:
        return i
    (t,) = [w for w in W if target(w, "one")]
    ok = tuple(n - a for (n, _), a in zip(h, gaps(h, t)))
    stopped = [i for i in SLOTS if ok[i] < quota[i] and h[i][0] == m]
    if stopped:
        need(len(stopped) == 1, "multiple exhausted coordinates")
        j = stopped[0]
        quota = tuple(ok[i] if i == j else e + 1 - ok[j] for i in SLOTS)
    return next(i for i in SLOTS if ok[i] < quota[i] and h[i][0] < m)


def test_sum(h, W, e, m):
    n = sum(k for k, _ in h)
    if n < 2 * e + 1:
        if n < 4:
            return n
        need(potential(h) <= n + 2, "potential precondition")
        choices = [
            i for i in SLOTS if h[i][0] < m and max(potential(plus(h, i, x)) for x in BITS) <= n + 3
        ]
        return min(choices, key=lambda i: h[i][0])
    ends = [w for w in W if target(w, "sum") != 1]
    others = [w for w in W if target(w, "sum") == 1]
    if len(ends) == 2:
        a, b = ends
        return next(i for i in SLOTS if h[i][0] < m and a[i] != b[i])
    (a,) = ends
    need(1 <= len(others) <= 2, "terminal ambiguity")
    options = [(sum(a[i] != b[i] for b in others), i) for i in SLOTS if h[i][0] < m]
    score, i = max(options)
    need(score, "no separating query")
    return i


def step(h, e, m, mode, adaptive=True):
    W = live(h, e)
    need(W, "data inconsistent with the promised number of errors")
    if len({target(w, mode) for w in W}) <= 1:
        return None, W
    if not adaptive or mode in ("table", "slope"):
        j = prefix(h, (e, e + 1, e + 1, e + 1))
    elif mode == "sum":
        j = test_sum(h, W, e, m)
    else:
        j = test_one(h, W, e, m)
    need(j in SLOTS and h[j][0] < m, "no fresh position")
    return j, W


def decode(read, goal="table", masks=(0, 0), errors=0, static=True, adaptive=True, trace=False):
    mode = price_mode(goal, masks)
    m = 16 if static else max(1, 4 * errors + 3)
    budget = bound(errors, m, mode, adaptive)
    need(budget is not None, "no unique answer can be guaranteed")
    h = EMPTY
    log = []
    while True:
        j, W = step(h, errors, m, mode, adaptive)
        if j is None:
            break
        need(len(log) < budget, "proven query limit exceeded")
        x, y = CELLS[j][h[j][0] % 16]
        r = read(x, y)
        need(r in BITS, "nonbinary answer")
        log.append((x, y, r))
        h = plus(h, j, r ^ base(x) ^ base(y))
    p, q, b = WORDS[W[0]]
    k = costs(p, q, masks)
    result = dict(
        goal=goal,
        reports=masks,
        errors=errors,
        static=static,
        adaptive=adaptive,
        worst=budget,
        used=len(log),
        compatible_pairs=len(W),
        bits=(k - 1).bit_length(),
    )
    if goal != "bits":
        result["codes"] = k
    if goal == "table":
        result["directions"] = [p, q, b]
        result["table"] = render(W[0])
    if trace:
        result["trace"] = log
    return result


def render(w):
    return "/".join(
        "".join(str(base(x) ^ base(y) ^ w[2 * factor(x) + factor(y)]) for y in PIVOTS) for x in PIVOTS
    )


def listed(z):
    a = z.split("/")
    need(
        len(a) == 8 and all(len(r) == 8 and set(r) <= {"0", "1"} for r in a), "expected eight 8-bit rows"
    )
    return dict(zip(product(PIVOTS, repeat=2), map(int, "".join(a))))


def corruption():
    u = vector(0, 0, 0)
    v = vector(1, 1, 0)
    a = listed(render(u))
    b = listed(render(v))
    test = [z for z in a if a[z] != b[z]]
    for z in test[:16]:
        a[z] = b[z]
    return "/".join("".join(str(a[x, y]) for y in PIVOTS) for x in PIVOTS)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--goal", choices=("table", "codes", "bits"), default="table")
    cli.add_argument("--reports", nargs=2, type=int, choices=range(8), default=(1, 1))
    cli.add_argument("--received", help="eight slash-separated rows of possibly corrupted pairing data")
    cli.add_argument("--errors", type=int, default=0)
    cli.add_argument("--transient", action="store_true")
    cli.add_argument("--fixed", action="store_true")
    cli.add_argument("--trace", action="store_true")
    cli.add_argument("--ambiguous", action="store_true")
    a = cli.parse_args()
    if a.ambiguous:
        print(corruption())
    elif not a.received:
        mode = price_mode(a.goal, a.reports)
        m = max(1, 4 * a.errors + 3) if a.transient else 16
        print(json.dumps(dict(mode=mode, worst=bound(a.errors, m, mode, not a.fixed))))
    else:
        need(
            not a.transient,
            "an offline array models fixed corruptions; use decode with an online oracle for transient errors",
        )
        D = listed(a.received)
        print(
            json.dumps(
                decode(lambda x, y: D[x, y], a.goal, a.reports, a.errors, True, not a.fixed, a.trace),
                indent=2,
            )
        )
