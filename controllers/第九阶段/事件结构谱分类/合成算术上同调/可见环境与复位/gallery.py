"""Read a representative, calculate both prices, synthesize a deterministic
controller for a visible cyclic environment. No environment-state read port."""

from argparse import ArgumentParser
import json
from visible import bases, details, bucket, basepaths, need
from tails import compact
from terms import instance, no_shared
from device import replay
from bill import basic, allocation
from patches import patched

CASES = {
    "small": (541, 64, (0, 3, 23)),
    "large": (541, 127, (0, 0, 6)),
    "overlap": (541, 95, (0, 0, 1194)),
    "free": (556, 26, (5, 0, 740)),
    "locked": (556, 26, (5, 0, 738)),
}


def pair(i, m, ids, r=5, table=False):
    b, A = next((b, A) for b, A in bases() if b["centre"] == i and b["mask"] == m)
    _, Z, _ = details(b, A)
    need(len(ids) == 3 and all(0 <= j < len(z.options) for z, j in zip(Z, ids)), "registration indices")
    L = [z.options[j] for z, j in zip(Z, ids)]
    E, _ = basic(A)
    V, D = patched(A, E, Z, L)
    need(len(V) == 51 + len(E) + sum(sum(allocation(z.target, *s)[0]) for z, s in zip(Z, L)), "solo")
    B = basepaths(A)
    R = compact(bucket(A))
    H, S, T, C, P = instance(A, Z, B, R, L)

    def overlap():
        return sum(map(len, S)) != len(set().union(*S)) and no_shared(H, B, P, len(S))

    x = replay(H, S, T, C, r, True)
    o = dict(
        centre=i,
        mask=m,
        options=ids,
        solo=len(V),
        r=r,
        price=x["states"],
        bits=(x["states"] - 1).bit_length(),
        mandatory=51 * r,
        extra=len(S),
        forced_overlap=overlap(),
        labels=[[n, sorted(h)] for n, h in zip(C, S)],
        incidences=x["incidences"],
        holes=sorted(set(B) | set(P)),
        contract=L,
    )
    if table:
        o.update(start=x["start"], rows=x["rows"])
    return o


def demo():
    W = {name: pair(*v) for name, v in CASES.items()}
    need(
        [(v["solo"], v["price"]) for v in W.values()]
        == [(54, 258), (55, 255), (57, 257), (51, 255), (53, 256)],
        "gallery",
    )
    need(W["overlap"]["forced_overlap"], "shared point")
    return W


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("name", nargs="?", default="small", choices=CASES)
    a.add_argument("--case", type=int, nargs=5, metavar=("CENTRE", "MASK", "X", "Y", "Z"))
    a.add_argument("--layers", type=int, default=5)
    a.add_argument("--table", action="store_true", help="append every code, readout, and successor")
    arg = a.parse_args()
    v = CASES[arg.name] if arg.case is None else (*arg.case[:2], tuple(arg.case[2:]))
    print(json.dumps(pair(*v, arg.layers, arg.table)))
