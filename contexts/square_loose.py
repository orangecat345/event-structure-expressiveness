"""Replay any two-copy deterministic controller without assuming convergence."""
from collections import Counter,defaultdict,deque
from pathlib import Path
from itertools import product
import json
from surplus import family

ROOT=Path(__file__).resolve().parent


def check_table(path):
    r,T=json.loads((ROOT/path).read_text(encoding='ascii'))
    K=len(T[0][0])
    assert len(T)==2 and all(len(row)==8 for row in T)
    assert 0<=r<K and all(len(line)==K and all(0<=q<K for q in line) for row in T for line in row)
    E,views,L=family(4,2)
    images=defaultdict(set)
    todo=deque([((),(),r)])
    G,U={},{}
    while todo:
        x,y,q=todo.popleft()
        if q in images[x,y]:continue
        images[x,y].add(q)
        for side,h in enumerate((x,y)):
            F=frozenset(h)
            for e in E-F:
                yes=e in L[h]
                assert G.setdefault((q,side,e,F&views[e]),yes)==yes
                if not yes:continue
                new=T[side][(4 if e[0]=='a' else 0)+int(e[1])][q] if e[0] in 'av' else q
                assert U.setdefault((q,side,e),new)==new
                todo.append((x+(e,),y,new) if side==0 else (x,y+(e,),new))
    assert set(images)==set(product(L,repeat=2))
    assert set().union(*images.values())==set(range(K))
    sizes=Counter(map(len,images.values()))
    return K,sorted(sizes.items()),len(G),len(U)


def check():
    stats=check_table('loose24_3s.json')
    assert stats==(24,[(1,1799),(2,826),(3,184)],6877,435)
    print('Surplus square: 24 codes with width 3',stats[1:])


if __name__=='__main__':check()
