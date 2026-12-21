"""Independent finite checks of shared tables, powers and cycle probes."""
from itertools import product
from math import ceil

WORDS = sorted({w[:j] for w in ('b','dac','cab','cba') for j in range(len(w)+1)})
PAIR = dict(a=[0,0,0,4,2], b=[2,3,4,2,0], c=[2,3,3,3,3], d=[2,3,3,3,3])
SINGLE = dict(a=[0,0,1], b=[1,2,1], c=[1,1,1], d=[1,1,1])


def block(k):
    roots, actions = [], {e:[] for e in 'abcd'}
    for table in [PAIR]*(k//2) + [SINGLE]*(k%2):
        base = len(actions['a'])
        roots.extend([base,base+1] if table is PAIR else [base])
        for e, row in table.items():
            actions[e].extend(base+i for i in row)
    # Infer one guard table from the *whole* set of histories and roots.
    guard, images = {}, {}
    for h in WORDS:
        zs = []
        for r in roots:
            z = r
            for e in h:
                z = actions[e][z]
            zs.append(z)
            for e in set('abcd')-set(h):
                visible = {'a':'abcd','b':'abcd','c':'','d':'a'}[e]
                key = e, z, frozenset(h).intersection(visible)
                allowed = (h+e in WORDS)
                assert guard.setdefault(key,allowed) == allowed
        assert len(set(zs)) == k
        images[h] = zs
    assert images['cab'] == images['cba']
    assert set().union(*map(set,images.values())) == set(range((5*k+1)//2))
    return images


def cycles(k):
    colours = [set() for _ in range(5)]
    for j in range(k//2):
        for i in range(5):
            colours[i].update((5*j+i,5*j+(i-2)%5))
    if k%2:
        for i,a in enumerate([0,1,0,1,2]):
            colours[i].add(5*(k//2)+a)
    assert all(len(s)==k for s in colours)
    assert set.union(*colours) == set(range(ceil(5*k/2)))
    guard = {}
    for i,s in enumerate(colours):
        for z,e in product(s,range(5)):
            view = None if i in (e,(e+1)%5) else i
            assert guard.setdefault((e,z,view),i==e) == (i==e)


def powers(n):
    # Check full joint images, using the independent product construction.
    images = block(2)
    seen = set()
    for hs in product(WORDS,repeat=n):
        image = set(product(*(images[h] for h in hs)))
        assert len(image)==2**n
        seen.update(image)
    assert len(seen)==5**n


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    for k in range(1,65):
        block(k)
        cycles(k)
    for n in range(1,5):
        powers(n)
    print('shared tables X and cycle probes k=1..64 OK')
    print('X product images n=1..4 k=2^n reachable=5^n OK')
