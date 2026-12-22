"""Exhaust finite label cases in the root-22 reduction. No SAT solver needed."""
from collections import Counter
from itertools import permutations,product
from square_search import Formula
from square_split import permutations as actions,lex


def normalized(triple,m):
    # Positions in a triple are 18, 19 and 23. An absent A label is -1.
    t,u,v=triple
    if t!=(2,2) or u[1]!=3:return False
    if m:return u[0]==3
    return u[0] in (-1,2) and v[0]==3 and v[1] in (-1,2)


def canon(T):
    for m in (1,0):
        for l,r in product(range(2),repeat=2):
            def ren(i,x):return i^x if i>=2 else i
            for t in permutations(T):
                if normalized([(ren(i,l),ren(j,r)) for i,j in t],m):return m
    raise ValueError(T)


def profiles():
    W=list(product(range(-1,4),repeat=2))
    roots=Counter()
    for a,b in W:
        if a>=0 and b not in (0,1) or b>=0 and a not in (0,1):
            roots['previous']+=1
        elif a==b==-1:roots['unused']+=1
        else:
            assert a in (0,1) and b in (0,1)
            roots['blocked']+=1
    assert roots=={'previous':20,'unused':1,'blocked':4}
    c=Counter()
    for t in product(W,repeat=3):
        if not all(any(a[p]==i and a[1-p] not in (0,1) for a in t)
                   for p,i in product(range(2),(2,3))):continue
        c[canon(t)]+=1
    print('Square root label patterns',sorted(roots.items()),'three slack colours',sorted(c.items()))


def symmetries():
    domain=list(product(range(2),range(4),range(24)))
    sizes=[]
    for b,m in product(range(2),repeat=2):
        group=[]
        for g in actions(b,m):
            img=tuple(g(*a) for a in domain)
            assert sorted(img)==domain
            assert all(g(p,i,c)[0]==g(p,0,0)[0] and g(p,i,c)[1]==g(p,i,0)[1]
                       and g(p,i,c)[2]==g(0,0,c)[2] for p,i,c in domain)
            for p,i,c in domain:
                u,j,t=g(p,i,c)
                assert (i<2)==(j<2)
                if c<16:assert (i==((c//4,c%4)[p]))==(j==((t//4,t%4)[u]))
                if c==22:assert t==22 and (not b or (i==0)==(j==0))
                if c==(20,16)[p]+i and i<2:assert t==(20,16)[u]+j
            for triple in product(product(range(-1,4),repeat=2),repeat=3):
                if not normalized(triple,m):continue
                target={c:[-1,-1] for c in (18,19,23)}
                for c,p in product((18,19,23),range(2)):
                    i=triple[(18,19,23).index(c)][p]
                    if i>=0:
                        u,j,t=g(p,i,c)
                        target[t][u]=j
                assert normalized([tuple(target[c]) for c in (18,19,23)],m)
            group.append(dict(zip(domain,img)))
        elements={tuple(g.values()) for g in group}
        assert len(group)==len(elements)
        assert all(tuple(f[g[a]] for a in domain) in elements for f,g in product(group,repeat=2))
        sizes.append(len(elements))
    assert sizes==[8,16,2,4]
    print('Square root-22 permutation groups',sizes)


def comparator():
    f=Formula()
    x=[f.var() for _ in range(4)]
    y=[f.var() for _ in range(4)]
    lex(f,zip(x,y))
    clauses=[list(map(int,row.split()[:-1])) for row in f.clauses]
    possible=set()
    for values in product((0,1),repeat=f.n):
        def true(q):return (q>0)==bool(values[abs(q)-1])
        if all(any(map(true,row)) for row in clauses):possible.add(values[:8])
    assert possible=={seq for seq in product((0,1),repeat=8) if seq[:4]>=seq[4:]}
    print('Square lex 4-bit pairs accepted',len(possible))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    profiles()
    symmetries()
    comparator()


if __name__=='__main__':check()
