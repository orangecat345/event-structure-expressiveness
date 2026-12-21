"""Single-start tests for surplus starts. Only raw occurrence flags are read."""
from itertools import combinations, permutations, product
from math import comb
from functools import lru_cache
from lift import insert

P=('probe',)
O=('root',)


@lru_cache(None)
def stirling(r,b):
    if r==0:return int(b==0)
    if b==0 or b>r:return 0
    return b*stirling(r-1,b)+stirling(r-1,b-1)


def patterns(r,b):
    """Labels in increasing order, first appearance is the representative."""
    def run(i,reps,pairs):
        if len(reps)>b or len(reps)+r-i<b:return
        if i==r:
            yield pairs
            return
        yield from run(i+1,reps+(i,),pairs)
        for j in reps:yield from run(i+1,reps,pairs+((i,j),))
    yield from run(0,(),())


def size(g,r,k):
    assert g>=1 and r>k>=2
    l=r-k+1
    h=stirling(r,k-1)
    c=comb(g,2)*r*r
    t=1+c+g*h*(l-1)
    b=c*comb(t,2)
    w=g*h*comb(t,l)
    return t,b,w,g*r*t+2*(b+w)+1


def markers(g,r,k):
    n=size(g,r,k)[0]
    for u,v in combinations(range(g),2):
        for i,j in product(range(r),repeat=2):
            for t,s in combinations(range(n),2):
                yield ('B',u,v,i,j,t,s)
    for u in range(g):
        for p in patterns(r,k-1):
            for ts in combinations(range(n),len(p)):
                yield ('W',u,p,ts)


def choice(u,i,t):return ('c',u,i,t)


def cross(m):
    _,u,v,i,j,t,s=m
    return choice(u,i,t),choice(v,j,t),choice(u,i,s),choice(v,j,s)


def slots(m):
    _,u,p,ts=m
    return tuple((choice(u,i,t),choice(u,j,t)) for (i,j),t in zip(p,ts))


def finish(m):return ('end',m)


def piece(m):
    """Map each word in a one-marker restriction to its role. No mixed markers exist."""
    L={():O,(P,):O,(m,):O,(m,P):O}
    def emit(branch,role,out=None):
        for h in [(m,)+branch,branch[:1]+(m,)+branch[1:]]:
            L[h]=role
            if out is not None:
                h=h+(finish(m),)
                L[h]=('yes',) if out else ('no',)
                if out:L[h+(P,)]=('yes',)
    def singleton(c):
        L[c,]=('first',*c[1:3])
        emit((c,),L[c,])
    if m[0]=='B':
        a,b,c,d=cross(m)
        for e in (a,b,c,d):singleton(e)
        for f,g in [(a,d),(d,a)]:emit((f,g),('U',))
        emit((b,d),('V',),True)
        emit((c,a),('W',),False)
    else:
        pairs=slots(m)
        for a,b in pairs:
            singleton(a)
            singleton(b)
        sides=[frozenset(row) for row in zip(*pairs)]
        for n in range(2,len(pairs)+1):
            for subset in combinations(pairs,n):
                for selected in product(*subset):
                    F=frozenset(selected)
                    out=(F==sides[0]) if F in sides else None
                    for branch in permutations(selected):
                        emit(branch,('set',frozenset(c[2] for c in selected)),out)
    return L


def check_semantics(m,L):
    ends={}
    futures={h:set() for h in L}
    for h in L:
        assert len(h)==len(set(h))
        insert(ends,frozenset(h),L[h])
        for i in range(len(h)+1):futures[h[:i]].add(h[i:])
    for h in L:
        for j in range(len(h)-1):
            h2=h[:j]+h[j:j+2][::-1]+h[j+2:]
            if h2 in L:
                assert futures[h]==futures[h2] and L[h]==L[h2]
    # The two sides of every test are distinguished at the blind probe.
    z=finish(m)
    if m[0]=='B':
        a,b,c,d=cross(m)
        assert L[a,m,d]==L[d,m,a]
        negative=(c,m,a,z)
        positive=(b,m,d,z)
    else:
        pairs=slots(m)
        A,B=zip(*pairs)
        for i,(a,b) in enumerate(pairs):
            rest=B[:i]+A[i+1:]
            assert L[a,m,*rest]==L[(m,)+B[:i]+A[i:]]
            assert L[b,m,*rest]==L[(m,)+B[:i+1]+A[i+1:]]
        positive=(m,)+A+(z,)
        negative=(m,)+B+(z,)
    assert positive+(P,) in L and negative in L and negative+(P,) not in L


def ordinary(m,k):
    """Use label i modulo k, and the root as the unique positive code."""
    if m[0]=='B':
        a,b,_,_=cross(m)
        A,B=(a[1],a[2]%k),(b[1],b[2]%k)
    else:
        _,u,p,_=m
        reps=set(range(len(p)+k-1))-{i for i,_ in p}
        missing=min(set(range(k))-{i%k for i in reps})
    def z(role):
        kind=role[0]
        if kind in ('root','yes'):return O
        if kind=='first':return role[1],role[2]%k
        if kind=='no':return (0,0)
        if kind=='set':
            return u,missing if any(i%k==missing for i in role[1]) else (missing+1)%k
        return A if kind=='W' else B
    return z


def check_piece(m,k):
    L=piece(m)
    check_semantics(m,L)
    events={e for h in L for e in h}
    z=ordinary(m,k)
    G,U={},{}
    for h,role in L.items():
        F=frozenset(h)
        for e in events-F:
            key=(z(role),e,F if e!=P else None)
            out=h+(e,) in L
            insert(G,key,out)
            if out:
                view=m if m in F and e[0]=='c' else None
                insert(U,(z(role),e,view),z(L[h+(e,)]))
    return len(L)


def check():
    for r in range(3,9):
        for k in range(2,r):
            patterns0=tuple(patterns(r,k-1))
            assert len(set(patterns0))==len(patterns0)==stirling(r,k-1)
            for p in patterns0:
                left={i for i,j in p}
                right={j for i,j in p}
                assert not left&right and len(left)==len(p)==r-k+1
    for g,r,k in [(1,4,2),(2,3,2),(1,4,3)]:
        t,b,w,n=size(g,r,k)
        allm=list(markers(g,r,k))
        assert len(allm)==b+w
        # Unused layer/label combinations still occur as singletons.
        first={choice(u,i,s) for u,i,s in product(range(g),range(r),range(t))}
        assert len(first|{e for m in allm for h in piece(m) for e in h})==n
        total=sum(check_piece(m,k) for m in allm)
        print(f'Grouped ordinary test g/r/k={g}/{r}/{k} layers={t} markers={b}+{w} '
              f'events={n} sum of local word counts={total} M={g*k+1}')
    # Repetition of a partition can be tested even when representatives recur in many slots.
    for r,k in [(5,3),(6,4)]:
        for p in patterns(r,k-1):
            check_piece(('W',0,p,tuple(range(len(p)))),k)


if __name__=='__main__':check()
