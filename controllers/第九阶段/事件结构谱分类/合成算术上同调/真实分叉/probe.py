"""Infer the minimum two-code price of a retained pairing. No access to controller internals."""

from cones import *
from argparse import ArgumentParser
from join import price
import json

ORDER = tuple(sorted(FORKS))
BASELINE = (53, 53)
POINTS = (BASELINE, (57, 53), (53, 57))
COORDS = tuple(product(ORDER, repeat=2))


def sigma(p, x):
    return int(x >= 197) if p == U else int((x & 8) == 0)


def pattern(p, q, b):
    return {z: sigma(p, z[0]) ^ sigma(q, z[1]) ^ b for z in COORDS}


def lines(D):
    return tuple("".join(str(D[x, y]) for y in ORDER) for x in ORDER)


def recognize(bits):
    a, l, r = bits
    need(all(v in (0, 1) for v in bits), "binary readings")
    p = V if l != a else U
    q = V if r != a else U
    b = a ^ sigma(p, 53) ^ sigma(q, 53)
    return p, q, b


def estimate(D, reports=(0, 0)):
    # Three queries require an explicit realizability promise. Otherwise inspect all cells.
    need(len(reports) == 2 and all(type(m) is int and 0 <= m < 8 for m in reports), "report masks")
    need(set(D) == set(COORDS) and set(D.values()) <= {0, 1}, "bad table")
    vals = tuple(D[t] for t in POINTS)
    p, q, b = recognize(vals)
    model = pattern(p, q, b)
    if model != D:
        for x, y in COORDS:
            if D[x, y] ^ D[x, 53] ^ D[53, y] ^ D[53, 53]:
                return dict(valid=False, kind="nonzero-square", rows=(53, x), cols=(53, y))
        t = next(z for z in COORDS if model[z] != D[z])
        return dict(
            valid=False,
            kind="flat-but-excluded",
            test=t,
            observed=D[t],
            expected=model[t],
            readings=vals,
        )
    K = price(p, q, reports)
    return dict(
        valid=True,
        readings=vals,
        swap_a=(int(p == V), int(q == V)),
        offset=b,
        reports=reports,
        minimum_codes=K,
        minimum_bits=(K - 1).bit_length(),
        pairs=lines(D),
    )


def parse_D(word):
    rows = word.split("/")
    need(
        len(rows) == 8 and all(len(z) == 8 and set(z) <= {"0", "1"} for z in rows),
        "8 slash-separated 8-bit rows",
    )
    return {z: int(u) for z, u in zip(COORDS, "".join(rows))}


def probes():
    modes = [(p, q, b) for p, q, b in product((U, V), (U, V), BITS)]
    D = [pattern(*t) for t in modes]
    need(
        tuple(lines(d) for d in D) == tuple(z["edges"] for z in signed_modes()["modes"]),
        "actual pivot order",
    )
    v = [tuple(d[z] for z in POINTS) for d in D]
    need(len(set(v)) == 8 and list(map(recognize, v)) == modes, "three insufficient")
    need(all(estimate(parse_D("/".join(lines(d))))["valid"] for d in D), "parse failure")
    # Even conditional on the first answer, all three prices are possible.
    for z in COORDS:
        for u in BITS:
            need(
                len({price(p, q) for (p, q, b), d in zip(modes, D) if d[z] == u}) == 3,
                "unexpected shortcut",
            )
    bad = D[0].copy()
    bad[202, 202] ^= 1
    r = estimate(bad)
    need(r["kind"] == "nonzero-square", "accepted a curved table")
    bad = {z: i ^ int(z[0] == 202) for z, i in D[0].items()}
    t = estimate(bad)
    need(t["kind"] == "flat-but-excluded", "accepted a flat false positive")
    for i, (p, q, b) in enumerate(modes):
        for g in range(16):
            for x, y in COORDS:
                x2 = x ^ (3 * (g & 1)) ^ (12 * ((g >> 1) & 1))
                y2 = y ^ (3 * (g & 1)) ^ (12 * ((g >> 1) & 1))
                need(
                    D[i][x, y] ^ D[i][x2, y] == int(p == V and g & 2 != 0)
                    and D[i][x, y] ^ D[i][x, y2] == int(q == V and g & 2 != 0),
                    "character failure",
                )
    return dict(triples=[list(a) + list(b) for a, b in zip(v, modes)], tests=POINTS, excluded=[r, t])


def prices():
    hist = Counter()
    for p, q, b in product((U, V), (U, V), BITS):
        for j, k in product(range(8), repeat=2):
            W = estimate(pattern(p, q, b), (j, k))
            z = W["minimum_codes"]
            h, i = 2 * j.bit_count(), 2 * k.bit_count()
            need(
                z
                == [2578, 3220, 3884][int(p == V) + int(q == V)]
                + h * (50 + 12 * (q == V))
                + i * (50 + 12 * (p == V))
                + h * i,
                "price polynomial",
            )
            need(W["minimum_bits"] == 12 + int(p == q == V and h + i >= 4), "price threshold")
            hist[W["minimum_bits"]] += 1
    need(hist == {12: 398, 13: 114}, "wrong histogram")
    return hist


def separation():
    from cycle import mixed, report, strong

    base = [v for v in ALL if not all(v)]

    def diff(v, w, J):
        if report(v, J) != report(w, J):
            return True
        return any(report(E[v][a], J) != report(E[w][a], J) for a in set(E[v]) & set(E[w]))

    cases = []
    for J in range(8):
        special = [mixed(i, h) for i in range(3) if J >> i & 1 for h in (1, 3)]
        for x in special:
            for y in base + special:
                need(x == y or diff(x, y, J), "layer re-use")
        cases.append(dict(mask=J, special=special))
    return dict(graph=strong(), base=len(base), checks=cases)


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    one = args.add_mutually_exclusive_group(required=True)
    one.add_argument("--table", help="eight slash-separated rows in pivot order")
    one.add_argument(
        "--promised", help="D(53,53) D(57,53) D(53,57) as a 3-bit word, assuming realizable"
    )
    args.add_argument("--reports", type=int, nargs=2, choices=range(8), default=[0, 0])
    a = args.parse_args()
    if a.promised is not None:
        D = pattern(*recognize(tuple(map(int, a.promised))))
    else:
        D = parse_D(a.table)
    v = estimate(D, a.reports)
    v["assumes_realizable"] = a.promised is not None
    print(json.dumps(v, indent=2))
