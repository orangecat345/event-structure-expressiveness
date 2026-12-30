"""Independent integer check of the branches using a minimum projection."""

from itertools import product
from catalogue import need
from collections import Counter


def anchor_min():
    # a,b directional, c common. e_s: nonisolated active labels.
    # mark two separated per direction or the isolated set, whichever larger.
    profiles = []
    for a, b in product(range(2, 38), repeat=2):
        c = 51 - a - b
        if c < 12:
            continue
        for i, j in product(range(min(6, a) + 1), range(min(6, b) + 1)):
            if i + j > 6:
                continue
            v = max(2, a - i) + max(2, b - j)
            o = max(12, c - 6 + i + j)
            need(v >= 4 and v + o >= 45 and o >= 12, "bad projection polygon")
            profiles.append((v, o))
    by_v = {v: min(m for w, m in profiles if w == v) for v in {x for x, _ in profiles}}
    score = min(v * p + w * o for (v, o), (w, p) in product(by_v.items(), repeat=2))
    need(score == 328, "two-axis minimum")
    return dict(profiles=len(profiles), by_v=sorted(by_v.items()), units=score)


def price(p, q):
    # D46 obstruction, 51 multiplier, exact 53x53. Only need 3 thresholds.
    if p == 52 or q == 52:
        return p * q
    if p == q == 53:
        return 2807
    if min(p, q) == 53:
        return 52 * max(p, q)
    return min(52 * max(p, q), min(51 * m + max(0, 144 - 2 * m) * 3 for m in range(54, 89)))


def audit():
    H = [(a, b) for a, b in product(range(52, 55), repeat=2) if a + b >= 105]
    answers = []
    for (u, v), (w, x) in product(H, repeat=2):
        L = price(u, w)
        R = price(v, x)
        need(L + R >= 5511 and 3 * L + 2 * R >= 13726, "fork prices")
        if min(u, v, w, x) >= 53:
            need(min(L, R) >= 2807, "no 52")
        answers.append([u, v, w, x, L, R])
    r52 = 41 * 51 + 11 * 50
    s51 = 43 * 51 + 3 * 50 + 3 * 52 + 2 * 53 + 6 * 2
    need((r52, s51) == (2641, 2617), "retained")
    A = {"E": 144, "S": 192}
    bills = {}
    for k, n in A.items():
        bills["ATB51-" + k] = 40 * s51 + 5 * 5511 + 4 * (5 * 52 + 4 * 44) + n
    bills["ATB52"] = 40 * r52 + 5 * 5511 + 4 * (5 * 52 + 2 * 44)
    bills["TBB52"] = 43 * r52 + 3 * 2500 + 13726
    unit = anchor_min()["units"]
    bills["TTB51"] = 43 * s51 + 3 * 2500 + 13726 + 3 * unit
    bills["TBB51"] = 43 * 2595 + 3 * 2500 + 5 * 2807 + 3 * unit
    need(min(bills.values()) == 134104 > 2578 * 52, "unresolved branch")
    return dict(side_prices=answers, large=r52, small=s51, cases=bills)


if __name__ == "__main__":
    print(audit()["cases"], anchor_min())
