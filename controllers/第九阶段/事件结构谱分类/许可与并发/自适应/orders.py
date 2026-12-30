"""Enumerate preorders through seven points up to relabeling.
Every step adds one point with an arbitrary lower ideal and upper filter.
"""
from math import factorial
from itertools import permutations, product
from readrows import need, bits, subsets
from cuts import generated, cuts, classes, screen

def transpose(P):
    return tuple(sum(1<<i for i,x in enumerate(P) if x>>j&1) for j in range(len(P)))

def canonical(P):
    Q=transpose(P)
    # Isomorphism invariants partition the points. Among labelings respecting
    # the partition take the least incidence word. True twins cost one orbit.
    colors={}
    n=len(P)
    for i,(a,b) in enumerate(zip(P,Q)):
        key=(a.bit_count(),b.bit_count(),(a&b).bit_count())
        colors.setdefault(key,[]).append(i)
    def candidates(L):
        i=L[0]
        if (all(P[i]==P[j] and Q[i]==Q[j] for j in L[1:]) or
            all(P[i]^(1<<i)==P[j]^(1<<j) and Q[i]^(1<<i)==Q[j]^(1<<j) for j in L[1:])):
            return (tuple(L),)
        return permutations(L)
    best=None
    for lists in product(*(candidates(colors[k])for k in sorted(colors))):
        order=sum(lists,())
        candidate=tuple(sum((P[x]>>y&1)<<i for i,y in enumerate(order)) for x in order)
        if best is None or candidate<best:best=candidate
    return best

def extend(P):
    n=len(P);U=(1<<n)-1
    ideals=[x for x in subsets(U) if all(P[i.bit_length()-1]&~x==0 for i in bits(x))]
    for a in ideals:
        v=sum(1<<i for i,y in enumerate(P) if not a&~y)
        for bx in ideals:
            b=U^bx
            if b&~v:continue
            yield tuple(y|((b>>i&1)<<n) for i,y in enumerate(P))+(a|(1<<n),)

def layers(q):
    old={()}
    yield old
    for _ in range(q):
        old={canonical(P) for F in old for P in extend(F)}
        yield old

def scan(q,orders,variant):
    """(a,d) classify a column with every point active.
    a points are only triggers, d only consequences, all others are both.
    """
    V=(1<<q)-1
    asks=[x for x in screen(q+1,variant) if x<=V]
    need(all(x in asks and V^x in asks for x in bits(V)),'missing end probes')
    bound={};witness={};distinct=0
    for P in sorted(orders):
        D={1<<i:y for i,y in enumerate(P)}
        reply={x:not any(D[j]&~x for j in bits(x)) for x in asks}
        r=sum(i for i in bits(V) if not reply[i])
        b=sum(i for i in bits(V) if not reply[V^i])
        if r|b!=V:continue
        G=generated(V,(x for x,t in reply.items() if t))
        if D!=G:continue
        distinct+=1
        extra=classes(V,G,[x for x,t in reply.items() if not t])
        a=(r&~b).bit_count();d=(b&~r).bit_count()
        w=sum(1 for x in bits(r&~b) if D[x].bit_count()==2 and D[x]&b&~r)
        k=a,d,w;v=len(extra)
        if q==7 and variant=='even' and v>3:
            need(w==0 and a<=4,'expensive column')
            if v>=10 and a>=3:
                need((v,a,d)==(12,4,3) and
                     all(D[x]==(x|b if x&r else x) for x in bits(V)) and
                     sorted(extra.values())==sorted([[(b^y)|x] for x in bits(r) for y in bits(b)]),
                     'top pattern')
        if v>bound.get(k,-1):
            bound[k]=v;witness[k]=P
    return distinct,bound,witness

def scores(h):
    from itertools import combinations_with_replacement
    for t in combinations_with_replacement(range(h),h):
        if 2*sum(t)==h*(h-1) and all(2*sum(t[:i])>=i*(i-1) for i in range(h)):
            yield t

def rough(h,b):
    value=[max([0]+[v for (a,d,w),v in b.items() if a>=i and d>=h-1-i])
           for i in range(h)]
    z=max((sum(value[i] for i in t),t) for t in scores(h))
    return dict(upper=z[0],sizes=z[1],value=value)

from itertools import combinations_with_replacement
# Expensive = at least four classes. On the high vertices the orientation
# is transitive. A low vertex l must complete every cycle l -> i -> j -> l.
# For each i its sole consequence in this column can name only one j.
def cap(b,h,t,mode,w=0):
    return max([0]+[x if mode else min(3,x) for (a,d,W),x in b.items()
          if a>=t and d>=h-1-t and (x>3 if mode else W>=w)])
def heavy(h,m,b):
    l=h-m
    # one bit = high earlier than low
    ok=[]
    for s in range(1<<m):
        r=[]
        for i in range(m):
            if not s>>i&1:
                v=(s>>(i+1)).bit_count()
                if v>1:break
                if v:r.append(i)
        else:ok.append((s,len(r)))
    out=0;witness=None
    for seq in combinations_with_replacement(ok,l):
        high=[m-1-i+sum(s>>i&1 for s,w in seq) for i in range(m)]
        v=[cap(b,h,t,True) for t in high]
        if not min(v):continue
        low=[max(cap(b,h,t+j,False,w) for j in range(l)) for s,w in seq for t in [m-s.bit_count()]]
        if sum(v+low)>out:out=sum(v+low);witness=(high,v,seq,low)
    return out,witness

def eight():
    from math import comb
    L=list(layers(7))
    counts=list(map(len,L))
    need(counts==[1,1,3,9,33,139,718,4535],'order catalogue')
    s,b,w=scan(7,L[-1],'even')
    need(s==1904 and max(b.values())==56,'screen catalogue')
    low=[rough(h,b) for h in range(1,5)]
    top={str(h)+'_'+str(m):heavy(h,m,b) for h in range(5,9) for m in (4,5)}
    need(max(x['upper'] for x in low)==56,'small tournament')
    need(all(heavy(h,4,b)[0]<=56 and heavy(h,5,b)[0]<=59 for h in range(5,9)),
         'large tournament')
    # At m=5 the first two columns see at least 4 and 3 outgoing arrows.
    # Replacing either top value by 9 costs at least 3. If both are 12,
    # three mandatory rows coincide. They are {i} plus two of the three
    # outside vertices, for i=2,3,4.
    for y in (5,6,7):
        A0=sum(1<<x for x in (1,2,3,4));D0=255^1^A0
        A1=sum(1<<x for x in (2,3,4,y));D1=255^2^A1
        def needed(A,D):return {(D^z)|x for x in bits(A) for z in bits(D)}
        common=needed(A0,D0)&needed(A1,D1)
        need(common=={(D0^(1<<y))|(1<<i) for i in (2,3,4)},'forced overlap')
    first=sum(comb(8,k) for k in (1,2,4,6))
    T=127
    hidden=[x for x in subsets(T) if x.bit_count() in (3,5)]
    need(len(hidden)==56 and first==134,'hard table')
    return dict(preorders=counts,screen_preorders=s,first=first,second=56,
            upper=first+56,sharp_for_this_screen=True,small=low,large=top,
            profile=[dict(a=a,d=d,sole=z,bound=b[(a,d,z)],order=P) for (a,d,z),P in sorted(w.items())],
            hard_hidden=sorted(hidden))
