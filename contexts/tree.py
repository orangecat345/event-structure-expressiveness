"""Erase probes and compare the two concrete systems for every small oriented graph."""
from itertools import combinations, product
from collections import Counter
from lift import insert

H=('type',)


def cases(n):
    pairs=list(combinations(range(n),2))
    for signs in product((-1,0,1),repeat=len(pairs)):
        yield tuple(p if a==1 else p[::-1] for a,p in zip(signs,pairs) if a)


def replay(n,edges,tree,compact=False):
    v=[('vertex',i) for i in range(n)]
    probes=[('edge',i,j) for i,j in edges]
    if compact:
        assert tree and n>=2
        probes=[('tail',i) for i in sorted({a for a,b in edges})]
    ev=v+([] if compact else [H])+probes
    # Abstract names before probe erasure. Root=-1.
    def before(w):return next((e[1] for e in w if e[0]=='vertex'),-1)
    def ready(w):
        if not w:return set(v+[H] if tree and not compact else v)
        t=before(w)
        if tree and (t<0 or len(w)>1):return set()
        S={p for p in probes if p[1]==t}
        if not tree:S.add(H)
        return S-set(w)
    def view(w,e):
        if compact:
            if e[0]=='vertex':return frozenset()
            hidden={v[e[1]]}|{v[j] for i,j in edges if i==e[1]}
            return frozenset(w).intersection(v)-hidden
        if e==H:return frozenset()
        avail=frozenset(w if tree else (a for a in w if a in v))
        if e[0]=='edge':return avail-{v[e[1]],v[e[2]]}
        return avail
    todo=[()]
    L={}
    keys={}
    updates={}
    while todo:
        w=todo.pop()
        t=before(w)
        L[w]=ready(w)
        for e in ev:
            if e in w:continue
            ok=e in L[w]
            key=e,view(w,e)
            insert(keys,(t,key),ok)
            if ok:
                after=before(w+(e,))
                insert(updates,(t,e),after)
                assert after==(e[1] if e in v else t)
                todo.append(w+(e,))
            if e==H:assert ok==((t<0) if tree else (t>=0))
        if tree:assert len(w)<=2
    # Required conflicts are exactly the root join and the input graph.
    bad={frozenset((a,b)) for (a,key),legal in keys.items()
         for b in range(-1,n) if keys.get((b,key),legal)!=legal}
    assert bad=={frozenset((-1,i)) for i in range(n)}|set(map(frozenset,edges))
    # Edge updates and type updates are identity. A shared colour on
    # nonadjacent vertices therefore creates no further obligations.
    swaps=0
    for w,out in L.items():
        for a,b in combinations(out,2):
            if a in L[w+(b,)]:
                assert b in L[w+(a,)] and L[w+(a,b)]==L[w+(b,a)]
                assert not tree and a not in v and b not in v
                assert before(w+(a,b))==before(w+(b,a))
                swaps+=1
    return len(L),swaps


def check():
    for n in range(1,5):
        z=Counter()
        for edges in cases(n):
            for tree in (True,False):
                words,squares=replay(n,edges,tree)
                if tree:assert words==2+n+len(edges) and squares==0
                z[tree]+=words
            if n>=2:
                w,s=replay(n,edges,True,True)
                assert w==1+n+len({i for i,j in edges}) and s==0
                z['compact']+=w
        print('graph selectors',n,'vertices',3**(n*(n-1)//2),'oriented graphs,',
              z[True],'tree prefixes,',z[False],'original prefixes,',
              z['compact'],'compact prefixes')
    ring=[(i,(i+1)%5) for i in range(5)]
    assert replay(5,ring,True)==(12,0)
    assert replay(5,ring,False)==(26,5)
    print('C5 tree 11 events, 12 prefixes, 0 squares; original 26 prefixes, 5 squares')
    orientations=[[(i,j) if f else (j,i) for (i,j),f in zip(ring,bits)]
                  for bits in product((0,1),repeat=5)]
    sizes=Counter(replay(5,A,True,True)[0]-1 for A in orientations)
    assert min(sizes)==8
    witness=[(0,1),(2,1),(2,3),(4,3),(4,0)]
    assert {frozenset(e) for e in ring}=={frozenset(e) for e in witness}
    assert replay(5,witness,True,True)==(9,0)
    print('C5 compact tree event counts across all orientations',sorted(sizes.items()))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check()
