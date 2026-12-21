"""Check the full-language upper bounds directly on reachable (class,code) pairs."""
from collections import defaultdict, deque
from itertools import product

MAXIMA = 'b', 'dac', 'cab', 'cba'
L = {s[:i] for s in MAXIMA for i in range(len(s)+1)}
ACTIONS = 'abcd'
VIEWS = {'a':'bc', 'b':'d', 'c':'', 'd':'a'}
TABLE = {
    2: {'a':(0,0), 'b':(1,1), 'c':(1,1), 'd':(1,1)},
    3: {'a':(0,0,1), 'b':(1,2,1), 'c':(1,1,1), 'd':(1,1,1)},
}


def norm(h):
    return 'cab' if h=='cba' else h


def put(v,i,x):
    return v[:i]+(x,)+v[i+1:]


def audit(radices, table=TABLE):
    """Do not assume cross-copy commutation or same-class equality of codes."""
    n=len(radices)
    root=(('',)*n,(0,)*n)
    seen, queue={root}, deque([root])
    blocks, guard, keys=defaultdict(set), {}, {}
    while queue:
        h,q=queue.popleft()
        blocks[h].add(q)
        for i,s in enumerate(h):
            for e in ACTIONS:
                if e in s:continue
                view=frozenset(s).intersection(VIEWS[e])
                key=q,i,e,view
                yes=s+e in L
                assert guard.setdefault(key,yes)==yes, (s,key)
                if not yes:continue
                next_q=put(q,i,table[radices[i]][e][q[i]])
                assert keys.setdefault((q,i,e),next_q)==next_q
                pair=put(h,i,norm(s+e)),next_q
                if pair not in seen:
                    seen.add(pair)
                    queue.append(pair)
    assert set(blocks)==set(product({norm(h) for h in L},repeat=n))
    assert set.union(*blocks.values())==set(product(*(range(r) for r in radices)))
    widths={h:len(u) for h,u in blocks.items()}
    assert max(widths.values())==widths[('cab',)*n]==2**radices.count(2)
    return len(blocks),len(seen),len({q for h,q in seen}),max(widths.values())


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for i in range(4):
        print(i,audit((3,)*i+(2,)*(3-i)))
