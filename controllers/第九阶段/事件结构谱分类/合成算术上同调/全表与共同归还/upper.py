"""A dense 134056-code Moore controller. A product is stored as two
small transition tables. The update has no physical-state argument."""

import sys, json, hashlib
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(1, str(BASE.parent / "两份两码"))
import partners
from layout import E, ALL, START, flags, need, data, point
from collections import Counter, defaultdict


def compile_tables(shift=0):
    U = data(shift)
    F = partners.lift(partners.middle(0))
    code = {x: i for i, b in enumerate(F) for x in b}
    out = []
    moves = []
    for i, B in enumerate(F):
        values = {tuple(flags(x)) for x in B}
        need(len(values) == 1, "solo outputs")
        out.append(list(values.pop()))
        d = {}
        for x in B:
            for a, y in E[x].items():
                need(d.setdefault(a, code[y]) == code[y], "solo transition")
        moves.append([d.get(a) for a in range(12)])
    return dict(
        pair=U,
        solo=dict(start=code[START], outputs=out, transition=moves),
        count=52 * len(U["labels"]),
        start=U["start"] * 52 + code[START],
    )


def answer(T, k):
    a, b = divmod(k, 52)
    return T["pair"]["outputs"][a] + [T["solo"]["outputs"][b]]


def update(T, k, i, letter):
    if not (0 <= k < T["count"] and 0 <= i < 3 and 0 <= letter < 12):
        raise ValueError("range")
    a, b = divmod(k, 52)
    if i == 2:
        b = T["solo"]["transition"][b][letter]
    else:
        a = T["pair"]["transition"][a][12 * i + letter]
    if a is None or b is None:
        return None
    return a * 52 + b


def export(shift=0):
    return (json.dumps(compile_tables(shift), sort_keys=True, separators=(",", ":")) + "\n").encode(
        "ascii"
    )


def reachable(T, axes):
    n = 0
    init = ((START,) * axes, T["start"])
    seen = {init}
    todo = [init]
    R = defaultdict(set)
    for cuts, k in todo:
        R[cuts].add(k)
        for i, x in enumerate(cuts):
            wanted = T["outputs"][k] if axes == 1 else T["outputs"][k][i]
            need(wanted == list(flags(x)), "readout")
            for a, y in E[x].items():
                w = T["transition"][k][i * 12 + a]
                need(type(w) is int and 0 <= w < len(T["outputs"]), "undefined")
                p = cuts[:i] + (y,) + cuts[i + 1 :]
                if (p, w) not in seen:
                    todo.append((p, w))
                    seen.add((p, w))
                n += 1
    need(len(R) == 272 ** axes and len({k for y, k in seen}) == len(T["outputs"]), "unreached labels")
    return dict(
        rows=len(R),
        pairs=len(seen),
        edges=n,
        width=Counter(map(len, R.values())),
        codes=len(T["outputs"]),
    )


def replay(shift=0):
    dump = export(shift)
    T = json.loads(dump)
    U = T["pair"]
    V = T["solo"]
    need(
        T["count"] == 134056
        and T["start"] == U["start"] * 52 + V["start"]
        and U["actions"] == [[a, i] for i in (0, 1) for a in range(12)],
        "interface",
    )
    P = reachable(U, 2)
    Q = reachable(V, 1)
    # For every code and every input, check the dense arithmetic and wire order.
    live = 0
    hist = Counter()
    for k in range(134056):
        x, y = divmod(k, 52)
        need(answer(T, k) == [*U["outputs"][x], V["outputs"][y]], "mux")
        for i in range(3):
            for a in range(12):
                z = update(T, k, i, a)
                u = U["transition"][x][i * 12 + a] if i < 2 else x
                v = V["transition"][y][a] if i == 2 else y
                if u is None or v is None:
                    need(z is None, "invalid completion")
                else:
                    live += 1
                    need(type(z) is int and divmod(z, 52) == (u, v), "update")
    for u, i in P["width"].items():
        for v, j in Q["width"].items():
            hist[u * v] += i * j
    need(sum(hist.values()) == 272**3 and max(hist) == 2, "width")
    return dict(
        shift=shift,
        start=T["start"],
        hash=hashlib.sha256(dump).hexdigest(),
        bytes=len(dump),
        pair=P,
        solo=Q,
        labels=P["codes"] * Q["codes"],
        width=hist,
        cuts=sum(hist.values()),
        states=P["pairs"] * Q["pairs"],
        edges=P["edges"] * Q["pairs"] + P["pairs"] * Q["edges"],
        table_slots=134056 * 36,
        defined_slots=live,
    )


if __name__ == "__main__":
    from argparse import ArgumentParser

    a = ArgumentParser(description=__doc__)
    a.add_argument("--table", type=int, choices=(0, 1))
    c = a.parse_args()
    if c.table is not None:
        sys.stdout.buffer.write(export(c.table))
    else:
        print(json.dumps([replay(i) for i in (0, 1)], indent=2))
