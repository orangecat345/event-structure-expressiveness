"""Discharge the period formula against physical predecessor prices.
Use the actual earlier generators and replay tables from their reset."""

from pathlib import Path
import sys, json
from ring import chain, schedule
from period import analyze, need

MJ = Path(__file__).resolve().parent.parent / "前驱与分数覆盖"
sys.path.insert(0, str(MJ))
from layered import specs, uniform, mask, make, validate, diff
from program import program, environment
from cost import faces, maximal, trim, checked
from diamonds import plant, change, audit_map, hprime
from pcontroller import premium, pure
from pure import Closure, extract
from audit import audit


def missing(k):
    V, F = chain(k)
    # Compute the minimal nonfaces independently of the switches.
    out = []
    for s in range(1, 1 << len(V)):
        if not any(s & ~f == 0 for f in F) and not any(a & s == a for a in out):
            out.append(s)
    return tuple(out)


def pair():
    _, F = chain(2)
    bad = missing(2)
    toggle = 63 ^ F[0]
    need(len(bad) == 7 and toggle in bad and toggle.bit_count() == 3, "one triangle")
    # The two new names are cone points. Six disabled slots set h=124
    # without adding any active constraint.
    slots = list(bad)
    for w in [2, 3]:
        slots += [z for z in uniform(8, w) if z not in bad][:3]
    X = specs(8, 3, slots, set(bad) - {toggle})
    Y = specs(8, 3, slots, bad)
    need(hprime(X) == hprime(Y) == 124, "block count")
    return X, Y


def case(S, prime):
    F = maximal(faces(S))
    V = analyze(F)
    cold = S == pair()[0]
    need(V["period"] == (1 if cold else 2) and V["fractional"] == "2", "phase identity")
    if prime:
        G, T, I = plant(S)
        structure = G.validate()
        evidence = audit_map(G, T)
        display = pure(T)
    else:
        T = make(S)
        structure = validate(T)
        evidence = extract(T)
        display = Closure(T).proof(S["w"])
    return T, dict(structure=structure, visible=display, source=evidence, period=V, h=len(T["blocks"]))


def actual(T, b, prime, shape="cycle"):
    S = T["spec"]
    opt = checked(S, 2 * b, b)
    env = environment(2 * b, shape)
    J = (premium if prime else program)(T, env, opt)
    pay = audit(J)
    expected = (256 if prime else 32) * b + int(S == pair()[1] and b % 2 == 1)
    need(pay["codes"] == expected and pay["width"] == 3, "replayed cost")
    return pay, J


def coupled(prime, demands=(1, 2, 3)):
    X, Y = pair()
    T, left = case(X, prime)
    U, right = case(Y, prime)
    delta = (change if prime else diff)(T, U)
    need(left["visible"] == right["visible"], "different pure lists")
    runs = []
    for b in demands:
        shape = ("line", "cycle", "star")[b % 3]
        a = actual(T, b, prime, shape)[0]
        c = actual(U, b, prime, shape)[0]
        runs.append(dict(b=b, shape=shape, relaxed=a, full=c))
    return dict(left=left, right=right, changed=delta, runs=runs)


def common():
    # Two groups with identical first price, derivative and real spectrum.
    K = [2, 3]
    sets = [missing(k) for k in K]
    slots = set().union(*sets)
    w = max(s.bit_count() for s in slots)
    h = w * w + 3
    n = max(len(chain(k)[0]) for k in K)
    n = (1 << (2 * h + n - 1).bit_length()) - 2 * h
    tasks = []
    display = []
    result = []
    for k, B in zip(K, sets):
        S = specs(n, w, slots, B)
        T = make(S)
        tasks.append(T)
        stat = validate(T)
        show = Closure(T).proof(w)
        display.append(show)
        V, F = chain(k)
        cone = (1 << n) - (1 << len(V))
        out = []
        for b in range(1, 7):
            L = [f | cone for f, a in zip(F, schedule(k, b, False)) for _ in range(a)]
            need(all(not any(s & x == s for s in B) for x in L), "physical layer")
            plan = trim(n, 2 * b, h, [b] * n, L)
            J = program(T, environment(2 * b), plan)
            pay = audit(J)
            need(pay["codes"] == (2 * h + n) * b + int(b % k != 0), "combined readback")
            out.append(pay)
        result.append(dict(k=k, structure=stat, display=show, runs=out))
    need(display[0] == display[1], "changed component")
    return dict(n=n, w=w, h=h, slots=len(slots), changed=diff(*tasks), models=result)


if __name__ == "__main__":
    from argparse import ArgumentParser

    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--prime", action="store_true")
    cli.add_argument("--relaxed", action="store_true")
    cli.add_argument("--table", action="store_true")
    cli.add_argument("-b", type=int, default=1)
    cli.add_argument("--joint", action="store_true")
    a = cli.parse_args()
    if a.joint:
        r = common()
    else:
        if a.b < 1:
            cli.error("positive demand required")
        T, v = case(pair()[int(not a.relaxed)], a.prime)
        pay, J = actual(T, a.b, a.prime)
        r = J if a.table else dict(plant=v, replay=pay)
    print(json.dumps(r, sort_keys=True))
