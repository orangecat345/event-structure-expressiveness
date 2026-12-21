"""A tag lift, the shared terminal diagrams and direct verification of all keys."""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'recovery'))
from residues import DUAL, CONV, MAX
import background


def actions(k):return 'abc' if k=='Y' else 'abcd'


def cl(k,h):return CONV[k][0] if h==CONV[k][1] else h


def local(k,h,e):
    if k!='X':return frozenset()
    return frozenset(dict(a='abcd',b='abcd',c='',d='a')[e]).intersection(h)


def step(k,z,e):
    a=actions(k)
    q=list(z)
    q[a.index(e)]=(q[a.index(e)]+1)%3
    if k=='Y' and e=='a':q[3]=(q[3]+z[1])%3
    return tuple(q)


def extend(k,z,h):
    for e in h:z=step(k,z,e)
    return z


def insert(table,key,value):
    if table.setdefault(key,value)!=value:
        raise AssertionError((key,value,table[key]))


def lifted(k):
    # A row is indexed by a local swap class. Check both paths first.
    words=DUAL[k]
    assert set(words)=={h[:j] for h in MAX[k] for j in range(len(h)+1)}
    code_set=set()
    G,U={},{}
    rows=[]
    for r,z in product(range(2),product(range(3),repeat=4)):
        row={}
        for h in words:
            x=cl(k,h)
            q=words[h][r],extend(k,z,h)
            insert(row,x,q)
            code_set.add(q)
            for e in actions(k):
                if e in h:continue
                insert(G,(q,e,local(k,h,e)),h+e in words)
                if h+e in words:
                    y=words[h+e][r],extend(k,z,h+e)
                    insert(U,(q,e),y)
        assert len(row)==len(set(row.values()))==len(words)-1
        rows.append(row)
    assert len(code_set)==81*(7 if k=='Z' else 5)
    assert all(len({row[h] for row in rows})==len(rows) for h in rows[0])
    return rows,len(code_set)


def match(x,y):
    iy={q:h for h,q in y.items()}
    r=frozenset((h,iy[q]) for h,q in x.items() if q in iy)
    assert len({a for a,b in r})==len({b for a,b in r})==len(r)
    assert not {a for a,b in r}&{b for a,b in r}
    return r


def templates(words,r):
    # f sends i,j to U,V and g sends i,j to W,U. All other labels stay fresh.
    A={h:('U',r,h) for h in words}
    B={h:('V',r,h) for h in words}
    C={h:('W',r,h) for h in words}
    for x,y in r:
        B[y]=A[x]
        C[x]=A[y]
    assert not set(B.values())&set(C.values())
    assert match(A,B)==match(C,A)==r
    return A,B,C


def verify_local(k,rows):
    G,U={},{}
    for row in rows:
        for h in DUAL[k]:
            q=row[cl(k,h)]
            for e in actions(k):
                if e in h:continue
                insert(G,(q,e,local(k,h,e)),h+e in DUAL[k])
                if h+e in DUAL[k]:insert(U,(q,e),row[cl(k,h+e)])


def catalogue(k):
    rows,volume=lifted(k)
    keys=tuple(rows[0])
    cache={}
    sizes=Counter()
    hit=None
    for i,j in combinations(range(len(rows)),2):
        r=match(rows[i],rows[j])
        sizes[len(r)]+=1
        if r not in cache:
            cache[r]=templates(keys,r)
            verify_local(k,cache[r])
        u,v,w=cache[r]
        for a,b in ((u,v),(w,u)):
            f={}
            for c,d in ((rows[i],a),(rows[j],b)):
                for h in keys:insert(f,c[h],d[h])
        if r and (hit is None or len(hit[-1])<len(r)):hit=i,j,r
    assert hit is not None
    # Across repeated blocks only the empty matching arises.
    assert frozenset() in cache and len(rows)==162
    aux=3*len(keys)+sum(3*len(keys)-2*len(r) for r in cache)
    print(k,'starts',len(rows),'codes',volume,'pairs',sorted(sizes.items()),
          'distinct matchings',len(cache),'auxiliary codes <=',aux)
    i,j,r=hit
    third=next(h for h in range(len(rows)) if h!=i and h!=j and
               not match(rows[i],rows[h]) and not match(rows[j],rows[h]))
    return [rows[i],rows[j],rows[third]]


def replay(k,rows,data):
    """All prefixes, all fresh queries and update keys, all local and cross swaps."""
    L,events,swaps=data
    words=DUAL[k]
    n=len(rows)
    keys=list(rows[0])
    maps={(z,):{h:(z,h) for h in keys} for z in ('root','yes','no')}
    for i,row in enumerate(rows):maps['start',i]=row
    for i,j in combinations(range(n),2):
        r=match(rows[i],rows[j])
        for z,table in zip('UVW',templates(keys,r)):maps[z,i,j]=table
    def code(h,b):return maps[L[b]][cl(k,h)]
    G,U={},{}
    all_codes=set()
    for h,b in product(words,L):
        q=code(h,b)
        all_codes.add(q)
        for e in actions(k):
            if e in h:continue
            insert(G,(q,e,local(k,h,e)),h+e in words)
            if h+e in words:insert(U,(q,e,None),code(h+e,b))
        for e in events:
            if e in b:continue
            gv,uv=background.observations(e,b)
            insert(G,(q,e,gv),b+(e,) in L)
            if b+(e,) in L:insert(U,(q,e,uv),code(h,b+(e,)))
    assert all(code(CONV[k][0],b)==code(CONV[k][1],b) for b in L)
    assert all(code(h,x)==code(h,y) for h,(x,y) in product(words,swaps))
    cross=0
    for h,b in product(words,L):
        q=code(h,b)
        for e in events:
            if b+(e,) not in L:continue
            uv=background.observations(e,b)[1]
            for a in actions(k):
                if h+a not in words:continue
                assert U[U[q,e,uv],a,None]==U[U[q,a,None],e,uv]==code(h+a,b+(e,))
                cross+=1
    print(k,'3-column joint replay, prefix pairs',len(L)*len(words),'codes',len(all_codes),
          'guard keys',len(G),'update keys',len(U),'cross squares',cross)


def small(n,d=1):
    """Two exact code counts. Only the marker identity is read on choices."""
    L,events,swaps=background.semantics(n,d)
    background.check_wiring(n,L,events,swaps,d)
    for strict in (True,False):
        def q(h):
            z=L[h]
            if z[0]=='no' or z[0]=='W':return 0
            if z[0]=='start':return z[1] if strict else 1
            if z[0]=='V':return 1
            if z[0]=='yes' or z[0]=='root':return n if strict else 2
            assert z[0]=='U'
            if strict:return z[2]
            m=next(e for e in h if e[0]=='m')
            a,_,_,opposite=background.roles(m)
            assert h[-1] in (a,opposite)
            return int(h[-1]==opposite)
        G,U={},{}
        for h in L:
            for e in events:
                if e in h:continue
                gv,uv=background.observations(e,h)
                insert(G,(q(h),e,gv),h+(e,) in L)
                if h+(e,) in L:insert(U,(q(h),e,uv),q(h+(e,)))
        counts={}
        for h in L:counts.setdefault(frozenset(h),set()).add(q(h))
        assert max(map(len,counts.values()))==(1 if strict else 2)
        assert all(q(x)==q(y) for x,y in swaps)==strict
        assert len({q(h) for h in L})==(n+1 if strict else 3)
    print('B',n,d,'prefixes',len(L),'events',len(events),'swaps with suffixes',len(swaps),
          'strict',n+1,'width two',3)
    return L,events,swaps


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    small(2)
    data=small(3)
    small(4)
    small(3,3)
    for k in 'XYZ':replay(k,catalogue(k),data)


if __name__=='__main__':check()
