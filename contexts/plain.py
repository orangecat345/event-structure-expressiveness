"""The first optimal retention of an optional-signal system with no new reads."""
from itertools import product
from functools import lru_cache
from exposure import Expose,G,C,X,Y,dag,insert


def width(m,a):
    return m//2+a


def dual(m,a):
    return m//2-a


def slots(m,a):
    for i in range(width(m,a)):
        yield i,0
        if i<dual(m,a):yield i,1


def passive(x,i,m,a):
    return x==1 or (x==0 and i<dual(m,a))


@lru_cache(None)
def links(m,a):
    source=list(product(range(m),range(dual(m,a))))
    target=[(x,i) for x,i in product(range(m),range(width(m,1-a)))
            if not passive(x,i,m,1-a)]
    assert len(source)==len(target)==m*dual(m,a)
    return dict(zip(source,target)),dict(zip(target,source))


def number(m,a,x,z,i,t):
    return a*m**3+2*((x*m+z)*width(m,a)+i)+t


def squash(m,a,i,t):
    b=dual(m,a)
    return 2*i+t if i<b else b+i


def gate(m,g,a,x,z,i,t):
    """One total update per gate, no phase input."""
    if a!=g:return a,x,z,i,t
    if passive(x,i,m,a):return a,0,z,i,t
    u,j=links(m,1-a)[1][x,i]
    return 1-a,z,u,j,t^1


def pre(m,a,z,i,w,F,x,y,c,d):
    # Orient the two histories relative to the stored side.
    if a:x,y,c,d=y,x,d,c
    if not F or G[1-a] not in F:
        if w:
            u,j=links(m,a)[0][z,i]
            return 1-a,u,x,j,c
        if not F:return a,1,z,i,0
        return a,x,z,i,c
    if G[a] not in F:return a,1-w,z^y,i,d^w
    return a,x,z^y,i,c^d^w


def row(B,F,starts):
    m=1<<B.p
    x=sum(1<<i for i in B.J if X(i) in F)
    y=sum(1<<i for i in B.K if Y(i) in F)
    c=int(C[0] in F)
    d=int(C[1] in F)
    j,k=B.select(F)
    if k is None:
        return [number(m,*pre(m,a,z,i,w,F,x,y,c,d)) for a,z,i,w in starts]
    u=int(X(j) in F and Y(k) in F)
    v=int(Y(k) in F)
    return [2*((m if a else x)*(m*m)+(z^(x if a else y))*m+squash(m,a,i,w^c^d))
            +(v if a else u) for a,z,i,w in starts]


def verify(d,conditional):
    B=Expose(d,d,conditional)
    L,stats=dag(B)
    m=1<<d
    starts=[(a,z,i,w) for a,z in product(range(2),range(m)) for i,w in slots(m,a)]
    K=2*m*m*(m+1)
    h=2*m*m
    assert len(starts)==h
    z={F:row(B,F,starts) for F in L}
    assert all(len(set(a))==h for a in z.values())
    assert {q for a in z.values() for q in a}==set(range(K))
    keys=0
    for e in B.events:
        guard,update={},{}
        for F,out in L.items():
            if e in F:continue
            g,w=B.views(e,F)
            for t,q in enumerate(z[F]):
                insert(guard,(q,g),e in out)
                if e in out:insert(update,(q,w),z[F|{e}][t])
        if e in G:
            assert len(update)==K
            for a in (0,1):
                for args in product(range(m),range(m),range(width(m,a)),range(2)):
                    q=number(m,a,*args)
                    assert update[q,None]==number(m,*gate(m,e[1],a,*args))
        keys+=len(guard)+len(update)
    print('No extra reads',int(conditional),d,'configs/starts/codes/keys',len(L),h,K,keys,flush=True)


def check(full=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    for d in range(1,9):
        m=1<<d
        roots=set()
        for a in (0,1):
            S=list(slots(m,a))
            assert len(S)==m
            assert {(1-w,i) for i,w in S}=={(v,i) for v,i in product(range(m),range(width(m,a)))
                                            if passive(v,i,m,a)}
            for c in range(2):assert {squash(m,a,i,w^c) for i,w in S}==set(range(m))
            for z in range(m):
                for i,w in S:
                    root=pre(m,a,z,i,w,set(),0,0,0,0)
                    roots.add(root)
                    for b in range(2):
                        assert gate(m,b,*root)==pre(m,a,z,i,w,{G[b]},0,0,0,0)
        assert len(roots)==2*m*m
    print('Unobserved gates, slot inversion and root compatibility for d=1..8')
    for conditional,d in product((False,True),range(1,4 if full else 3)):verify(d,conditional)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    check(parser.parse_args().full)
