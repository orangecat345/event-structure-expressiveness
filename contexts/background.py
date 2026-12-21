"""One-start cost contexts of depth five. No inputs from the system under test."""
from itertools import combinations, product
from math import comb


def choices(n,d=1):
    return tuple(('c', i, t) for i in range(n) for t in range(d*comb(n,2)+1))


def markers(n,d=1):
    for i,j in combinations(range(n),2):
        for t,s in combinations(range(d*comb(n,2)+1),2):
            yield ('m', i, j, t, s)


END, ASK=('end',), ('ask',)


def roles(m):
    _,i,j,t,s=m
    return ('c',i,t), ('c',j,t), ('c',i,s), ('c',j,s)


def contract(n,multiplicity=1):
    """Rows are tagged by the controller's intended local copy, in order."""
    L={():('root',),(ASK,):('root',)}
    squares=[]
    for c in choices(n,multiplicity):
        L[c,]=('start',c[1])
    for m in markers(n,multiplicity):
        a,b,c,d=roles(m)
        L[m,]=L[m,ASK]=('root',)
        for x in (a,b,c,d):
            L[m,x]=L[x,m]=('start',x[1])
            squares.append(((m,x),(x,m)))
        squares.append(((m,a,d),(m,d,a)))
        for x,y,tag in [(a,d,'U'),(d,a,'U'),(b,d,'V'),(c,a,'W')]:
            for h in [(m,x,y),(x,m,y)]:
                L[h]=(tag,m[1],m[2])
                if tag in ('V','W'):
                    L[h+(END,)]=('yes',) if tag=='V' else ('no',)
                    if tag=='V':L[h+(END,ASK)]=('yes',)
    events=tuple(choices(n,multiplicity))+tuple(markers(n,multiplicity))+(END,ASK)
    return L,events,squares


def observations(e,h):
    """Fresh only. All views are projections of local occurrence flags."""
    gv=frozenset(h) if e!=ASK else frozenset()
    uv=frozenset(v for v in h if v[0]=='m') if e[0]=='c' else frozenset()
    return gv,uv


def square_closure(L,mode):
    """Expand generating swaps under all common suffixes, verify equal futures."""
    cont={h:set() for h in L}
    for x in L:
        assert len(set(x))==len(x)
        for i in range(len(x)+1):cont[x[:i]].add(x[i:])
    for x,y in mode:
        assert x[:-2]==y[:-2] and x[-2:]==y[-2:][::-1]
        assert cont[x]==cont[y]
        for z in cont[x]:
            assert L[x+z]==L[y+z]
            yield x+z,y+z


def semantics(n,d=1):
    L,events,swaps=contract(n,d)
    assert len(set(events))==len(events) and set(events)=={e for h in L for e in h}
    assert len(L)==2+len(choices(n,d))+24*len(tuple(markers(n,d)))
    assert max(map(len,L))==5
    eq=list(square_closure(L,swaps))
    # Every swap is explicit or a suffix of one. Here each set is one class.
    reps={h:h for h in L}
    def find(h):
        while reps[h]!=h:h=reps[h]
        return h
    for x,y in eq:reps[find(x)]=find(y)
    seen={}
    for h in L:assert seen.setdefault(frozenset(h),find(h))==find(h)
    return L,events,eq


def check_wiring(n,L,events,eq,multiplicity=1):
    # Verify the four common updates, the central coincidence and the final
    # direct conflict in the generated language, without using output tags.
    equations={frozenset((a,b)) for a,b in eq}
    def same_view(e,u,v):
        assert u+(e,) in L and v+(e,) in L
        assert observations(e,u)[1]==observations(e,v)[1]
    for m in markers(n,multiplicity):
        a,b,c,d=roles(m)
        same_view(m,(a,),(b,))
        same_view(m,(c,),(d,))
        same_view(d,(a,m),(b,m))
        same_view(a,(c,m),(d,m))
        for u,v in [((a,m,d),(m,a,d)),((m,a,d),(m,d,a)),((m,d,a),(d,m,a))]:
            assert frozenset((u,v)) in equations
        same_view(END,(b,m,d),(c,m,a))
        left=(b,m,d,END)
        right=(c,m,a,END)
        assert ASK not in left+right and ASK in events
        assert observations(ASK,left)[0]==observations(ASK,right)[0]
        assert left+(ASK,) in L and right+(ASK,) not in L
    # For n=3 exhaust all colourings of the 12 one-letter words with two codes.
    if n==3 and multiplicity==1:
        pairs=tuple(combinations(range(n),2))
        layers=tuple(product(range(n-1),repeat=n))
        count=0
        for z in product(layers,repeat=len(pairs)+1):
            bad=[next((i,j) for i,j in pairs if row[i]==row[j]) for row in z]
            assert len(set(bad))<len(bad)
            count+=1
        assert count==4096
