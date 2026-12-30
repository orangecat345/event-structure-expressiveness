"""Independent adversaries and exhaustive history checks."""

from functools import lru_cache
from reader import *
import reader
from pathlib import Path


def distance(h):
    # Four correlations suffice; generate the eight possible disagreement counts independently.
    n = sum(k for k, _ in h)
    a, b, c, d = (k - 2 * r for k, r in h)
    r = (a + b + c + d, a - b - c + d, a + b - c - d, a - b + c - d)
    return tuple((n - x) // 2 for t in r for x in (t, -t))


def walk(e, m, mode):
    allw = tuple(w for t in TEST for w in (t, tuple(x ^ 1 for x in t)))
    limit = bound(e, m, mode)
    current = {EMPTY}
    depth = 0
    seen = 0
    leaves = 0
    invalid = 0
    dup = 0
    largest = 0
    while current:
        new = set()
        seen += len(current)
        largest = max(largest, len(current))
        for h in current:
            pairs = [(w, d) for w, d in zip(allw, distance(h)) if d <= e]
            i, W = step(h, e, m, mode)
            need(
                sorted(W) == sorted(w for w, _ in pairs), "live set differs from independent calculation"
            )
            if mode == "sum":
                good = len({WORDS[w][0] + WORDS[w][1] for w, d in pairs}) == 1
            else:
                good = len({WORDS[w][:2] == (1, 1) for w, d in pairs}) == 1
            need(good == (i is None), "wrong stopping rule")
            if good:
                leaves += 1
                continue
            need(depth < limit and h[i][0] < m, "asked past capacity or budget")
            for z in BITS:
                if any(d + (w[i] != z) <= e for w, d in pairs):
                    next_h = plus(h, i, z)
                    if next_h in new:
                        dup += 1
                    new.add(next_h)
                else:
                    invalid += 1
        current = new
        depth += 1
    need(depth == limit + 1, "worst-case count mismatch")
    return dict(
        e=e,
        m=m,
        goal=mode,
        height=depth - 1,
        nodes=seen,
        leaves=leaves,
        pruned=invalid,
        shared=dup,
        max_layer=largest,
    )


def minimax(e, m, mode):
    # No use of the supplied protocol. Optimize over ALL adaptive choices of a column.
    labels = [target(w, mode) for w in EVEN]

    @lru_cache(None)
    def visit(left, uses):
        active = [i for i, c in enumerate(left) if c >= 0]
        if len({labels[i] for i in active}) < 2:
            return 0
        best = 4 * m + 1
        for j in SLOTS:
            if uses[j] == m or len({EVEN[i][j] for i in active}) <= 1:
                continue
            other = uses[:j] + (uses[j] + 1,) + uses[j + 1 :]
            worst = 0
            for z in BITS:
                v = tuple(max(-1, c - (w[j] != z)) for c, w in zip(left, EVEN))
                worst = max(worst, 1 + visit(v, other))
                if worst >= best:
                    break
            best = min(best, worst)
        return best

    a = visit((e,) * 8, (0,) * 4)
    n = visit.cache_info().misses
    visit.cache_clear()
    need((a if a <= 4 * m else None) == bound(e, m, mode), "minimax counterexample")
    return dict(e=e, m=m, goal=mode, optimal=a if a <= 4 * m else None, nodes=n)


def certificates():
    need(
        len(WORDS) == 8 and set(WORDS) == {z for z in product(BITS, repeat=4) if not sum(z) % 2},
        "parity",
    )
    need(list(map(len, CELLS)) == [16] * 4 and len(set().union(*CELLS)) == 64, "capacity")
    obs = listed(corruption())
    bad = []
    for w in WORDS:
        bits = listed(render(w))
        need(
            tuple(((bits[x, y] ^ base(x) ^ base(y))) for j, r in enumerate(CELLS) for x, y in r)
            == tuple(w[i] for i in SLOTS for _ in CELLS[i]),
            "bad normalization",
        )
        z = sum(bits[k] != obs[k] for k in bits)
        if z <= 16:
            bad.append((w, z))
    need(len(bad) == 2 and all(z == 16 for w, z in bad), "bad ambiguity example")
    for mode in ("one", "sum", "slope", "table"):
        for i, j in product(SLOTS, repeat=2):
            if i == j:
                continue
            need(
                any(
                    target(w, mode) != target(z, mode) and {t for t in SLOTS if w[t] != z[t]} == {i, j}
                    for w, z in product(WORDS, repeat=2)
                ),
                "not all pairs need protection",
            )
    return dict(pivots=PIVOTS, classes=CELLS, ambiguous=corruption(), within16=bad)


def cross():
    # First compare against the fork signs extracted by the previous experiment.
    source = Path(__file__).resolve().parent.parent / "真实分叉" / "verified.json"
    data = json.loads(source.read_bytes())
    tables = {k["original"]["export_sha256"]: k for k in data["extended"]["machines"]}
    tests = Counter()
    actual = Counter()
    need(len(tables) == 8, "machine count")
    for machine in tables.values():
        s = machine["original"]
        D = "/".join(s["actual"])
        p, q, b = int(s["left"] == 3), int(s["right"] == 3), s["offset"]
        w = vector(p, q, b)
        need(render(w) == D, "mismatch to enumerated forks")
        for j, k, count, _ in machine["all_masks"]:
            need(count == costs(p, q, (j, k)), "machine price")
            for goal in ("table", "codes", "bits"):
                mode = price_mode(goal, (j, k))
                for z in WORDS:
                    u, v, d = WORDS[z]
                    m = costs(u, v, (j, k))
                    same = {
                        "table": z == w,
                        "codes": count == m,
                        "bits": (count - 1).bit_length() == (m - 1).bit_length(),
                    }[goal]
                    need(same == (target(z, mode) == target(w, mode)), "wrong goal quotient")
                baseD = listed(D)
                L = decode(lambda x, y: baseD[x, y], goal, (j, k))
                need(
                    L["bits"] == (count - 1).bit_length()
                    and L.get("codes", count) == count
                    and L.get("table", D) == D,
                    "incorrect noiseless diagnosis",
                )
                tests[mode] += 1
        for e in (1, 5, 10, 15):
            for goal, masks in [
                ("codes", (1, 1)),
                ("codes", (1, 2 + 1)),
                ("bits", (4, 1)),
                ("table", (0, 0)),
            ]:
                field = listed(D)
                for x, y in CELLS[(e + b) % 4][:e]:
                    field[x, y] ^= 1
                log = decode(lambda x, y: field[x, y], goal, masks, e, trace=True)
                seen = {(x, y) for x, y, r in log["trace"]}
                need(len(seen) == log["used"], "read a fixed bad cell twice")
                K = costs(p, q, masks)
                need(
                    log["bits"] == (K - 1).bit_length()
                    and log.get("codes", K) == K
                    and log.get("table", D) == D,
                    "incorrect noisy diagnosis",
                )
                actual[goal] += 1
    return dict(noiseless=tests, noisy=actual)


if __name__ == "__main__":
    print(cross())
    print(walk(2, 3, "sum"))
