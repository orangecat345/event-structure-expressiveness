"""Simultaneously optimal preserved-start tables for the depth-five contexts."""
from itertools import combinations
from background import semantics, observations


def cube(n):
    # r is a binary vector modulo complementation; freeze its top bit at zero.
    k=1<<(n-1)
    mask=2*k-1
    def q(i,r):return r ^ (mask if r>>i&1 else 0) ^ (mask ^ ((2<<(i))-1))
    rows=[[q(i,r) for r in range(k)] for i in range(n)]
    for i,row in enumerate(rows):
        assert set(row)=={a for a in range(2*k) if not a>>i&1}
    for i,j in combinations(range(n),2):
        assert all(((q(i,r)>>j)^(q(j,r)>>i))&1 for r in range(k))
    return rows


def tables(n,full=False):
    k=1<<(n-1)
    rows=cube(n)
    high=[2*k+r for r in range(k)]
    positive=[r for r in range(k)]
    negative=[r+k for r in range(k)]
    U={}
    for i,j in combinations(range(n),2):
        fi={q:r for r,q in enumerate(rows[i])}
        fj={q:r for r,q in enumerate(rows[j])}
        A=[None]*k
        for q in fi.keys() & fj.keys():
            x,y=fi[q],fj[q]
            assert x!=y and A[x] is None and A[y] is None
            A[x]=positive[y]
            A[y]=negative[x]
        assert None not in A and len(set(A))==k
        U[i,j]=A
    if full:
        L,events,swaps=semantics(n)
        def code(tag):
            if tag[0]=='root' or tag[0]=='yes':return high
            if tag[0]=='start':return rows[tag[1]]
            if tag[0]=='U':return U[tag[1:]]
            if tag[0]=='V':return positive
            return negative
        C={h:code(tag) for h,tag in L.items()}
        assert all(len(set(a))==k for a in C.values())
        assert all(C[h]==C[j] for h,j in swaps)
        assert set().union(*map(set,C.values()))==set(range(3*k))
        G,D={},{}
        for h,row in C.items():
            for e in events:
                if e in h:continue
                gv,uv=observations(e,h)
                allowed=h+(e,) in C
                for r,q in enumerate(row):
                    assert G.setdefault((q,e,gv),allowed)==allowed
                    if allowed:
                        z=C[h+(e,)][r]
                        assert D.setdefault((q,e,uv),z)==z
        print('shared B',n,'starts',k,'codes',3*k,'root-prefix pairs',k*len(L))
    return k


def check():
    for n in range(2,13):tables(n,n<=4)
    print('binary layer injections and all matching endpoints n=2..12 checked')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check()
