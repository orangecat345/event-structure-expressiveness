"""Finite facts used by the three-dimensional relaxation."""
from cases import CASES,key,read,paired,demand
from axes import SUCC
from itertools import combinations,product,permutations
from witness import apart,diagram
from collections import Counter
from functools import lru_cache

# Bits in an outgoing activation mask. Bits 16 and 32 are not observations:
# 16 permits either answer at F, and 32 marks an unspecified nonempty mask.
B,H,F,D,ANY,OTHER=1,2,4,8,16,32
def port(G,d=0):
    Q,Y,N,T=G
    c=1<<(4*d)
    out=set()
    for i in Q:
        v,t=T[i].get((d,1)),T[i].get((d,0))
        no_e=N[i]&(3*c) or v is not None and (Y[v]&c or i==v)
        no_d=Y[i]&c or t is not None and (N[t]&c or i==t)
        if no_e and no_d:out.add(i)
    return out

def singles():
    counts=Counter()
    weak=Counter()
    best=[10]*8
    patterns=paired.restrictions()
    for t in paired.tables():
        G=diagram({(i,):v for i,v in enumerate(t)})
        Q,Y,N,T=G
        edges={(i,j)for i,j in combinations(Q,2)if apart(G,i,j)}
        triangles=[z for z in combinations(Q,3) if all(e in edges for e in combinations(z,2))]
        counts[len(Q)]+=1
        demand(len(Q)>=3 and (len(Q)>3 or port(G)),'single cost',t)
        demand(bool(triangles)==(paired.mask(t)is None),'axis check',t)
        demand(any(all(t[i]==t[j]for i,j in pat)for pat in patterns)==bool(triangles),'bad trigger',t)
        if not triangles:
            weak[len(Q)]+=1
            demand(len(Q)>=5,'weak cost',t)
            continue
        demand(any(t[0]in L for L in triangles),'no triangle through empty',t)
        for m in range(8):
            live={t[i]for j,i in enumerate([1,4,7])if (m>>j)&1}
            for _ in Q:
                live|={q for q in Q if live.intersection(T[q].values())}
            best[m]=min(best[m],max(6+len(live.intersection(L))for L in triangles))
    demand(best==[6,7,8,8,8,8,9,9],best)
    demand([counts[k]for k in range(3,9)]==[15,111,174,90,17,1])
    demand([weak[k]for k in range(3,9)]==[0,0,8,20,9,1])
    return dict(legal=sum(counts.values()),weak=sum(weak.values()),patterns=len(patterns),weight=best)

# A row of the weak/weak cost table gives lower bounds on k at
# p<=4,...,p<=10 (last column also holds with no ceiling on p).
COST=((25,25,21,21,18,15,12),
      (25,25,18,18,16,14,12),
      (25,25,17,17,14,12,12))

def cases_check(census):
    # To prove an entry g, all prices below g must be ruled out. The
    # rectangle for p<=5 may impose silence since any activation gives p>=6.
    def test(c,k,w,t):
        K,W,m,s,r=c
        return m!=2 and K>=k and W>=min(k,w) and (m==0 or w<=5) and min(s,r)>=t
    for t in range(3):
        for p,k in enumerate(COST[t],4):
            rank=100 if p==10 else p
            flags=9 if t==2 else t
            checks=[c for c in CASES if test(c,k-1,rank,flags)]
            demand(checks,'missing rectangle',t,p,k)
            for c in checks:
                for a,b,u,v,x,y,n in census[key(c)]['rows']:
                    demand(a>rank or b>=k or max(x,y)>flags,'bad rectangle',t,p,k,c)
    demand(not census[key((16,8,2,9,1))]['rows'],'mixed')
    demand(not any(census[key(c)]['rows']for c in CASES[9:]),'silent')
    for p in range(4,13):
        k=COST[2][min(6,p-4)]
        demand(k+p>=21 and (p>8 or k+p>=22) and k+2*p>=29)
        if k+2*p==29:demand((k,p)==(17,6))
    bucket=[r for r in census[key((18,8,0,9,9))]['rows']if r[:2]==[6,17]]
    demand(sum(r[-1]for r in bucket)==252)
    demand(all(sorted((u,v))==[0,15]for _,_,u,v,*tail in bucket))
    return 252

def reverse(r):
    p,k,u,v,x,y=r
    return p,k,v,u,y,x

def weakens(a,b):
    """Every concrete history summarized by b may be represented by a."""
    def arrow(s,t):
        if not s or not t:return s==t
        if (s&D)!=(t&D):return False
        if (s&7)&~t:return False
        return bool(s&ANY or (not(t&ANY) and (s&F)==(t&F)))
    return (a[0]<=b[0] and a[1]<=b[1] and a[4]<=b[4] and a[5]<=b[5]
            and arrow(a[2],b[2]) and arrow(a[3],b[3]))

def raw(census):
    out=set()
    # These five rectangles are used for retaining the masks; the other
    # exclusions supply only numerical bounds. Rectangle order is fixed.
    for c in CASES[:5]:
        for line in census[key(c)]['rows']:
            h=tuple(line[:-1])
            out.update([h,reverse(h)])
    # Outside all five rectangles. Saturate each portable lower bound at 2.
    # A higher true value still qualifies for exactly the same cap tests.
    for p in range(4,9):
        masks=[0,OTHER|ANY,D|H|ANY] if p>=6 else [0]
        for x,y in product(range(3),repeat=2):
            k=max([12]+[K+1 for K,W,m,s,t in CASES[:5]
                        if p<=W and x<=s and y<=t])
            for u,v in product(masks,repeat=2):
                out.add((p,k,u,v,x,y))
    return out

def compress(census):
    values=raw(census)
    keep=[]
    for h in sorted(values):
        if not any(weakens(t,h)for t in keep):
            keep=[t for t in keep if not weakens(h,t)]
            keep.append(h)
    demand(all(any(weakens(t,h)for t in keep)for h in values),'uncovered')
    demand(all(reverse(h)in values for h in values),'lost orientation')
    return sorted(keep)

# Lexicographic order on directed non-loop edges. First edge = high bit.
@lru_cache(None)
def edges(n):
    return tuple(permutations(range(n),2))
def bits(g,n):
    return {e:(g>>j)&1 for j,e in enumerate(reversed(edges(n)))}
def sub(a,vertices):
    g=0
    for i,j in permutations(vertices,2):g=g*2+a[i,j]
    return g

TARGET={0:78,1:78,3:78,5:77,6:77,7:81,10:78,11:78,15:81,21:77,
        23:81,25:79,27:81,30:77,31:81,63:81}
@lru_cache(None)
def canonical(g,n=3):
    a=bits(g,n)
    return min(sub(a,s)for s in permutations(range(n)))
PRICES=tuple(TARGET[canonical(g)]for g in range(64))

def input_for_triples(rows,prices=PRICES):
    return (str(len(rows))+'\n'+
            '\n'.join(' '.join(map(str,row))for row in rows)+'\n'+
            ' '.join(map(str,prices))+'\n').encode('ascii')

if __name__=='__main__':
    s=read()
    print(singles(),cases_check(s),len(raw(s)),len(compress(s)))
