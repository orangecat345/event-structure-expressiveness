"""Local conflict replay, independent of SAT. Check both relaxed 23-code matrices."""
from itertools import product,combinations
from pathlib import Path
import json

from surplus import family,table

ROOT=Path(__file__).resolve().parent
BASE=range(9)
A=range(1,5)
T=range(5,9)
PAIRS=[(i,j) for i in range(4) for j in range(4) if i!=j]


def seed(path):
    data=json.loads((ROOT/path).read_text(encoding='ascii'))
    assert len(data)==9 and all(len(row)==9 for row in data)
    assert set().union(*map(set,data))==set(range(23))
    q={(s,t):data[s][t] for s,t in product(BASE,repeat=2)}
    for axis in (0,1):
        for c in range(23):
            positions={p[axis] for p in q if q[p]==c}
            assert len(positions&set(A))<=1 and len(positions&set(T))<=1
        def t(x,y):return q[x,y] if axis==0 else q[y,x]
        for x in (*A,*T):
            for u,v in combinations(BASE,2):
                if t(0,u)==t(0,v):assert t(x,u)==t(x,v)
        bad={t(x,y) for x in (1,2) for y in BASE}
        for i,j in PAIRS:
            for u,v in product(BASE,repeat=2):
                if t(0,u)==t(i+1,v):assert t(j+5,u) not in bad
    return q


def nexts(pair):
    for axis,x in enumerate(pair):
        if not x:
            for e in range(8):
                yield (axis,e),(e+1,pair[1]) if axis==0 else (pair[0],e+1)
        if x in A:
            for i,(j,k) in enumerate(PAIRS):
                if j+1==x:yield (axis,4+k),(9+i,pair[1]) if axis==0 else (pair[0],9+i)


def first_failure(q):
    """Close equivalence under simultaneous enabled keys, one propagation round at a time."""
    states=list(product(range(21),repeat=2))
    roots={s:s for s in states}
    def label(s):
        while roots[s]!=s:s=roots[s]
        return s
    def identify(x,y):roots[label(x)]=label(y)
    for x,y in combinations(q,2):
        if q[x]==q[y]:identify(x,y)
    for depth in range(5):
        colors={}
        tags={}
        rules={}
        merges=[]
        for s in states:
            u=label(s)
            if s in q and colors.setdefault(u,q[s])!=q[s]:return depth
            for axis,i in enumerate(s):
                tags.setdefault((u,axis),set()).add(i)
            for key,w in nexts(s):
                merges.append((w,rules.setdefault((u,key),w)))
        for S in tags.values():
            if len(S&set(A))>1 or len(S&set(T))>1:return depth
            if S&{1,2} and max(S)>=9:return depth
        for x,y in merges:identify(x,y)
    raise AssertionError('expected a visible violation')


def replay(rows):
    E,view,L=family(4,2)
    assert len(rows)==21 and all(len(t)==21 for t in rows)
    def index(h):
        events=[v for v in h if v[0] in 'av']
        if not events:return 0
        if len(events)==1:return int(events[0][1])+(1 if events[0][0]=='v' else 5)
        return 9+PAIRS.index(tuple(int(v[1]) for v in events))
    def code(x,y):return rows[index(x)][index(y)]
    G,U={},{}
    for x,y in product(L,repeat=2):
        z=code(x,y)
        for axis,h in enumerate((x,y)):
            F=frozenset(h)
            for e in E-F:
                out=e in L[h]
                assert G.setdefault((z,axis,e,F&view[e]),out)==out
                if out:
                    dest=code(x+(e,),y) if axis==0 else code(x,y+(e,))
                    assert U.setdefault((z,axis,e),dest)==dest
    return len(set().union(*map(set,rows))),len(G),len(U)


def check():
    early=seed('relax23.json')
    later=seed('phase23.json')
    assert early[0,6]==early[2,3] and early[8,6]==early[0,4]
    assert later[0,2]==later[6,5] and later[0,5]==later[3,5] and later[3,0]==later[3,3]
    assert first_failure(early)==1 and first_failure(later)==2
    print('Surplus square: two relaxed 23-code matrices fail after 1 and 2 rounds')
    S,U=table(4,2,1,True)
    r,=S
    part=[r]+[U[r,t+str(i)] for t in ('v','a') for i in range(4)]
    part+=[U[part[1+i],'a'+str(j)] for i,j in PAIRS]
    volume,g,u=replay([[5*i+j for j in part] for i in part])
    assert volume==25
    print(f'Surplus square: direct 25-code table, 2809 pairs guard/update={g}/{u}')


if __name__=='__main__':check()
