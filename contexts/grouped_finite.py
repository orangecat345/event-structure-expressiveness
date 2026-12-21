"""A finite surplus example measured below iota. Check local keys by marker type."""
from itertools import product, combinations
from fractions import Fraction
from functools import lru_cache
import grouped as group
import surplus
from lift import insert, templates, match

E,vis,L=surplus.family(4,2)
R,U=surplus.table(4,2,2,False)
# Core types: root, v_i, a_j, v_i a_j grouped by j. Suffixes are inert.
H=tuple(range(13))
D=15
p=[0]+[1]*4+[3,6,12,11]+[4,7,13,12]


def cell(h):
    a=[e for e in h if e[0] in 'va']
    if not a:return 0
    return int(a[-1][1])+(9 if len(a)==2 else 1 if a[0][0]=='v' else 5)


def base():
    q={}
    for h in L:
        t=tuple(R)
        for e in h:
            if e[0] in 'va':t=tuple(U[z,e] for z in t)
        insert(q,cell(h),t)
    assert set(q)==set(H)
    return q


q=base()


@lru_cache(None)
def row(b,t,i):
    return {x:('first',b,q[x][i],(t+p[x])%D) for x in H}


def admissible(r):
    left,right={x for x,y in r},{y for x,y in r}
    return not left&right and len(left)==len(right)==len(r)


def rev(r):return frozenset((y,x) for x,y in r)


def cover(contacts):
    cases=sorted([r for r in contacts if sorted(r)<=sorted(rev(r))],
                 key=lambda r:(-len(r),sorted(r)))
    out=[]
    for r in cases:
        opts=[(len(r-s),-len(s),i) for i,s in enumerate(out) if admissible(r|s)]
        if not opts:out.append(r)
        else:out[min(opts)[2]]|=r
    assert all(any(r<=s or rev(r)<=s for s in out) for r in contacts)
    return out


def verify_local(rows):
    """Every fresh guard and every enabled blind update of D, across all supplied rows."""
    G,W={},{}
    for v in rows:
        for h,out in L.items():
            z=v[cell(h)]
            for e in E-set(h):
                insert(G,(z,e,frozenset(vis[e].intersection(h))),e in out)
                if e in out:insert(W,(z,e),v[cell(h+(e,))])
    return {v[x] for v in rows for x in H}


def setrow(S):
    return {x:('seen',x,frozenset(q[x][i] for i in S)) for x in H}


def background_keys(m,lookup):
    """Replay an entire marker restriction for all 13 local cells."""
    words=group.piece(m)
    group.check_semantics(m,words)
    events={e for h in words for e in h}
    G,F={},{}
    data={h:lookup(role) for h,role in words.items()}
    classes={}
    for h,v in data.items():
        occurred=frozenset(h)
        insert(classes,occurred,v)
        for e in events-occurred:
            out=h+(e,) in words
            if e!=group.P:
                # Its guard can read the whole local occurred set.
                insert(G,(occurred,e),out)
            else:
                assert all((z[0]=='O')==out for z in v.values())
            if out:
                key=m if e[0]=='c' and m in occurred else None
                for x in H:insert(F,(v[x],e,key),data[h+(e,)][x])
    return len(data)*len(H)


def check():
    gs=[row(0,t,i) for t,i in product(range(D),range(4))]
    assert all(len(set(v.values()))==len(H) for v in gs)
    assert all(row(0,0,i)[x]!=row(0,0,j)[y]
               for i,j,x,y in product(range(4),range(4),H,H) if x!=y)
    assert len(verify_local(gs))==8*D
    cases=[]
    for i,j in product(range(4),repeat=2):
        for delta in range(1,D+1):
            u,v=row(0,0,i),row(int(delta==D),delta%D,j)
            cases.append((i,j,delta,match(u,v)))
    contacts={r for _,_,_,r in cases}
    assert all(rev(r) in contacts for r in contacts)
    table={s:templates(H,s) for s in cover(contacts)}
    o={x:('O',x) for x in H}
    z=row(0,0,0)
    aux=verify_local([o]+[v for triple in table.values() for v in triple])
    n=0
    for i,j,delta,r in cases:
        m=('B',0,1,i,j,0,1)
        s=next(t for t in table if r<=t or rev(r)<=t)
        u,v,w=table[s]
        if not r<=s:v,w=w,v
        def lookup(role):
            kind=role[0]
            if kind=='first':
                return row(0,0,i) if role[1]==0 else row(int(delta==D),delta%D,j)
            return dict(root=o,U=u,V=v,W=w,yes=o,no=z)[kind]
        n+=background_keys(m,lookup)
    # k=2 has one partition. Its lowest label is the representative.
    m=('W',0,((1,0),(2,0),(3,0)),(0,1,2))
    sets={role[1]:setrow(role[1]) for role in group.piece(m).values() if role[0]=='set'}
    additional=verify_local(list(sets.values()))
    for t in range(D):
        def lookup(role):
            if role[0]=='first':return row(0,t,role[2])
            if role[0]=='set':return sets[role[1]]
            return z if role[0]=='no' else o
        n+=background_keys(m,lookup)
    a=len(aux|additional)
    # Repeating all 15 phases in disjoint blocks adds 120 codes per block.
    b=1
    while 4*(8*D*b+a)>=17*(2*D*b+1):b+=1
    g=D*b
    cost=8*g+a
    t,cm,wm,events=group.size(g,4,2)
    assert (len(contacts),len(table),len(aux),len(additional))==(87,18,585,44)
    assert (g,cost)==(1260,10709) and Fraction(cost,2*g+1)<Fraction(17,4)
    print(f'Grouped D(4,2): {len(cases)} cross cases, {len(contacts)} contacts, '
          f'{len(table)} triples, {D} within cases, {n} word/cell pairs')
    print(f'Grouped D(4,2): G={g} T={t} cross={cm} within={wm} events={events}')
    print(f'Grouped D(4,2): {8*g} single + {len(aux)} root/triples + {len(additional)} seen, '
          f'M(DC)/M(C) <= {cost}/{2*g+1} < 17/4')


if __name__=='__main__':check()
