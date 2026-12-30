"""Recover one through table of growing causality in two parallel batches.
See the proof of the two-batch bound linked from README.md. The algorithm never asks for a
template or a hidden order. Identities are one-hot bits. No third calls.
"""
from itertools import combinations
from math import comb
from readrows import bits, subsets, need
from cuts import screen, generated, cuts

def describe(n,k):
    """Both types of incidence are visible on the first screen."""
    U=(1<<n)-1
    A={};B={};C={};D={};R={};N={}
    for e in bits(U):
        V=U^e
        r=sum(x for x in bits(V) if not k[x]&e)
        b=sum(y for y in bits(V) if not k[V^y]&e)
        R[e]=r; B[e]=b
        C[e]=r&b; A[e]=r&~b; D[e]=b&~r
        N[e]=V&~(r|b)
    H=sum(e for e in bits(U) if not N[e])
    for e,f in combinations(bits(U),2):
        need(not (R[e]&f and R[f]&e) and not (B[e]&f and B[f]&e),
             'the pair conditions fail')
    return dict(H=H,A=A,B=B,C=C,D=D,R=R,N=N)

def tournament(T,I):
    A=I['A'];D=I['D']
    return all((bool(A[e]&f)==bool(D[f]&e)) and
               (bool(A[e]&f)!=bool(A[f]&e))
               for e in bits(T) for f in bits(T^e))

def deletable(T,I,k):
    """All but at most two vertices permit deleting an H-neighbour.
    Two low-outdegree vertices are allowed. A low-outdegree directed
    triangle has a last event in a successful ordering.
    """
    A=I['A'];D=I['D']
    need(tournament(T,I),'not a tournament')
    S=0
    for e in bits(T):
        F=A[e]&T
        if F.bit_count()>=2 or any(k[x|y]&e for x in bits(F) for y in bits(D[e]&T)):
            S|=e
    need((T^S).bit_count()<=2,'unreachable triangle')
    while S.bit_count()>T.bit_count()-2:S^=S&-S
    return S

def upper(n,I,k):
    """Choose rows that may be omitted in the upper part of the lattice.
    A skipped non-forced row follows from meet/join of other positive rows.
    """
    U=(1<<n)-1
    H,A,C,D,N=[I[t] for t in ('H','A','C','D','N')]
    h=H.bit_count()
    outside=U^H
    if h==1 and C[H]==outside:
        # Every other column treats the unique active column as neutral.
        # Toggle it off, then use its positive singleton to reconstruct.
        return 'hub',lambda X:bool(H&X)
    if h<=1:
        return 'small',lambda X:H&X==H and X.bit_count()%2==0
    if h>=9:
        def skip(X):
            return X.bit_count()%2==0 and all(
                (A[e]&H&X).bit_count()>=2 or (D[e]&H&~X).bit_count()>=2
                for e in bits(H&~X))
        return 'large',skip
    M=sum(e for e in bits(outside) if not N[e]&H)
    if M:
        if h==2 and M.bit_count()==1 and all(C[e]==outside^M for e in bits(H)):
            # H and the extra point are pairwise active. All other points
            # ignore both original H coordinates.
            T=H|M;S=deletable(T,I,k)
            return 'triangle', lambda X: T&~X in (0,S)
        S=deletable(H,I,k)
        def skip(X):
            lack=H&~X
            return X.bit_count()%2==0 and (not lack or (lack.bit_count()==1 and lack&S!=0))
        return 'parity',skip
    S=deletable(H,I,k)
    rest=H^S
    force=sum(e for e in bits(outside) if not N[e]&rest)
    def skip(X):
        lack=H&~X
        return (not lack and not force&~X) or (lack.bit_count()==1 and lack&S!=0)
    return 'drop',skip

def plan(n,k):
    U=(1<<n)-1
    m=(n-2)//2
    I=describe(n,k)
    H,A,C,D=[I[t] for t in ('H','A','C','D')]
    # Rows prepared only from the first transcript. Maximal positive sets
    # avoiding y and minimal positive sets containing x are built by closure.
    def special(e):
        V=U^e
        yes=[x for x,t in k.items() if t&e]
        need(0 in yes and V in yes,'missing ends')
        lo=generated(V,yes)
        hi={y:0 for y in bits(V)}
        for z in yes:
            for y in bits(V^z):hi[y]|=z
        return lo,hi
    Q=set()
    if H.bit_count()==2 and all(C[e]==U^H for e in bits(H)):
        a=next(i for i in bits(H) if A[i]&H)
        b=a^H;T=U^H
        need(A[a]==b and D[b]==a and not A[b] and not D[a],'head direction')
        for z in subsets(T):
            Q.add(z);Q.add(z|a)
            if z not in k:Q.add(z|b)
        _,hi=special(a)
        for y in bits(T):Q.add(hi[y]|b)
        return 'pair',I,Q-set(k)
    mode,skip=upper(n,I,k)
    # Bulk of small untested rows is confined to one interval per fully
    # active event. The two preceding ranks of the screen need no exception.
    for e in bits(H):
        for z in subsets(C[e]):
            x=z|D[e]
            if x.bit_count()<=m:Q.add(x)
    for e in bits(U):
        V=U^e
        lo,hi=special(e)
        for x in bits(V&~I['B'][e]):
            for y in bits(V^x):Q.add(hi[y]|x)
        for y in bits(V&~I['R'][e]):
            for x in bits(V^y):Q.add(lo[x]&~y)
    for x in subsets(U):
        if x.bit_count()>m and not skip(x):Q.add(x)
    return mode,I,Q-set(k)

def learn(n,read):
    need(type(n) is int and 2<=n<=16,'two to sixteen events')
    U=(1<<n)-1
    k={0:U,U:0,**{U^e:e for e in bits(U)}}
    phases=[]
    def ask(rows):
        L=[]
        for x in sorted(set(rows)-k.keys()):
            v=read(x)
            need(type(v) is int and 0<v<=U and not x&v,'impossible reply')
            k[x]=v;L.append((x,v))
        phases.append(L)
    ask(screen(n,'middle'))
    mode,I,second=plan(n,k)
    ask(second)
    W=[0]*(U+1)
    for e in bits(U):
        G=generated(U^e,(x for x,t in k.items() if t&e))
        for y,t in cuts(U^e,G).items():
            if not t:W[y]|=e
    need(all(W[x]==v for x,v in k.items()),'contradictory answers')
    q=n-2
    if mode=='pair':
        need(sum(map(len,phases))<=3*(1<<q)-comb(q,q//2)+
              n+2*comb(n,2)+q,'pair budget')
    return dict(n=n,method='middle',mode=mode,partitions=I,phases=phases,
                queries=sum(map(len,phases)),table=W)
