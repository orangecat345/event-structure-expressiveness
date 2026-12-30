"""Blind deterministic updates for fork tasks. The update sees only a code and one action."""

from itertools import product
from parity import BITS, best, dims, need, odd, polar

STAR = 2
ALL = (0, 1, STAR)
TEST = None


def replace(v, d, x):
    return v[:d] + (x,) + v[d + 1 :]


def commands(sizes):
    return tuple((d, (i, x)) for d, m in enumerate(sizes) for i, x in product(range(m), ALL)) + tuple(
        (d, TEST) for d in range(len(sizes))
    )


def physical(cut, cmd):
    d, u = cmd
    if u is TEST:
        _, v = cut[d]
        if v == STAR:
            return None
        u = (v, v)
    return replace(cut, d, u)


def read(q):
    return q[0]


def initial(sizes):
    return ((0, 0),) * len(sizes)


def decode(cmd, raw):
    d, u = cmd
    if u is TEST:
        b = raw[d]
        need(b in BITS, "read of a private star")
        u = (b, b)
    return d, u[0], u[1]


class Baseline:
    """Dropping the branch preservation requirement."""

    def __init__(self, sizes):
        self.sizes = sizes
        self.start = ((0,) * len(sizes), (0,) * len(sizes))

    def step(self, q, cmd):
        modes, raw = q
        d, i, s = decode(cmd, raw)
        return replace(modes, d, i), replace(raw, d, s if s in BITS else 0)


class Pair:
    """Any binary edge assignment on two factors."""

    def __init__(self, D):
        self.D = D
        self.sizes = dims(D)
        need(min(self.sizes) >= 2, "two test targets")
        self.start = ((0, 0), (0, 0))

    def step(self, q, cmd):
        modes, raw = q
        d, i, s = decode(cmd, raw)
        p = replace(modes, d, i)
        if s == STAR:
            s = raw[1 - d] ^ self.D[p[0]][p[1]]
        return p, replace(raw, d, s)


class Product:
    """Two-factor memory times a last-value bit."""

    def __init__(self, D, z=2):
        self.D = D
        self.pair = Pair(D)
        self.sizes = self.pair.sizes + (z,)
        self.start = ((0, 0, 0), (0, 0, 0))

    def step(self, q, cmd):
        modes, raw = q
        d, i, s = decode(cmd, raw)
        if d == 2:
            return replace(modes, d, i), replace(raw, d, s if s in BITS else raw[d])
        m, w = self.pair.step((modes[:2], raw[:2]), cmd)
        return m + modes[2:], w + raw[2:]


class Aligned:
    """Two codes per cut at most. All potentials are supplied by a flat connection."""

    def __init__(self, signs):
        self.h = tuple(tuple(x) for x in signs)
        self.sizes = tuple(map(len, self.h))
        need(
            len(self.h) >= 2 and min(self.sizes) >= 2 and all(set(r) <= set(BITS) for r in self.h),
            "potential",
        )
        modes = (0,) * len(self.h)
        raw = (0,) * len(self.h)
        self.start = (modes, raw, self.h[0][0])

    def step(self, q, cmd):
        modes, raw, a = q
        d, i, s = decode(cmd, raw)
        p = replace(modes, d, i)
        w = replace(raw, d, a ^ self.h[d][i] if s == STAR else s)
        if not any(x ^ h[k] == a for x, h, k in zip(w, self.h, p)):
            a ^= 1
        return p, w, a


def flat(D, z=2):
    m, n = dims(D)
    return Aligned((*polar(D, tuple(range(m)), tuple(range(n))), (0,) * z))


class Three:
    """Width three, with one possible private star per unselected vertex."""

    def __init__(self, D, z=2, rect=None, *, sequence=None):
        self.D = D
        self.pair = Pair(D)
        self.sizes = self.pair.sizes + (z,)
        need(z >= 2, "two test targets")
        need(sequence is None or rect is None, "rectangle choice")
        self.rects = (
            tuple(sequence) if sequence is not None else (best(D) if rect is None else rect,) * z
        )
        need(len(self.rects) == z, "one rectangle per Z mode")
        self.h = tuple(polar(D, *r) for r in self.rects)
        self.start = ((0, 0, 0), (0, 0, 0), False)

    def common(self, p, w):
        return all(w[d] == self.h[p[2]][d][p[d]] for d in (0, 1))

    def fill(self, p, w):
        s, t = w[:2]
        h = self.D[p[0]][p[1]]
        if s == t == STAR:
            return 0, h
        if s == STAR:
            return t ^ h, t
        if t == STAR:
            return s, s ^ h
        return s, t

    def step(self, q, cmd):
        modes, raw, private = q
        d, i, s = decode(cmd, raw)
        p = replace(modes, d, i)
        bridge = raw[2] == 1 and self.common(modes, raw)
        if d == 2:
            # A shared Z command enters the common state only from the bridge.
            r = int(bridge and self.common(p, raw)) if s == STAR else s
            return p, self.fill(p, raw) + (r,), False
        if private or bridge:
            if s == STAR:
                a = self.h[p[2]][d][i]
                s = a if a is not None else STAR
            w = replace(raw, d, s)
            return p, w, not self.common(p, w)
        m, w = self.pair.step((modes[:2], raw[:2]), cmd)
        return m + modes[2:], w + raw[2:], False


def index(cut):
    return tuple(p[0] for p in cut)


def raw_at(cut):
    return tuple(p[1] for p in cut)


def regular_bits(D, modes, v):
    a, b = v[:2]
    for s, t in product(BITS, repeat=2):
        if a not in (s, STAR) or b not in (t, STAR):
            continue
        if a == b == STAR and s ^ t != D[modes[0]][modes[1]]:
            continue
        yield s, t


def intended(M, c):
    """Relation stated in the construction, independently of the transition function."""
    p = index(c)
    v = raw_at(c)
    if type(M) is Aligned:
        for a in BITS:
            w = tuple(s if s != STAR else a ^ h[i] for i, s, h in zip(p, v, M.h))
            if a in [s ^ h[i] for i, s, h in zip(p, w, M.h)]:
                yield p, w, a
        return
    if type(M) is Baseline:
        yield p, tuple(s if s in BITS else 0 for s in v)
        return
    for w in regular_bits(M.D, p, v):
        if type(M) is Pair:
            yield p, w
        elif type(M) is Product:
            for r in BITS:
                if v[2] in (r, STAR):
                    yield p, w + (r,)
        elif type(M) is Three:
            if v[2] in (0, STAR):
                yield p, w + (0,), False
            if v[2] == 1:
                yield p, w + (1,), False
        else:
            raise TypeError(type(M))
    if type(M) is Three and v[2] in (1, STAR):
        a, b = [h[i] for i, h in zip(p, M.h[p[2]])]
        e = tuple(next((u for u in (x, y) if u in BITS), STAR) for x, y in zip(v, (a, b)))
        yield p, e + (1,), e != (a, b)
