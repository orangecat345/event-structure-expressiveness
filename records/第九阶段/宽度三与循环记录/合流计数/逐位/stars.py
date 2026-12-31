"""Incidence lemma for OR scopes of size 2 or 3 and at most two such
scopes per input. A star cover and exact rational half-position prices.
"""
from binary import *
from fractions import Fraction as Q
from itertools import combinations_with_replacement
def B(n):
    return math.prod(2**(s-1)+1 for s in triples(n))
def types():
    for k in range(1,4):
        for c in range(max(k,2),4):
            for b in combinations_with_replacement([2,3],k):yield c,b
def token(c,b):
    if not c:return 1,Q(1)
    if not b:return 2*c,(1+Q(1,2**(c-1)))/2
    k=len(b)
    p=[Q(1,2**(s-1))for s in b]
    z=math.prod(1+x for x in p)+max(0,Q(1,2**(c-k))-math.prod(p))
    return c+sum(b)+(min(b)-1 if k==3 else 0),z/(1<<k)
bank=[(0,()),(2,()),(3,())]+list(types())
def costs():
    single=[];double=[];odd=[]
    for i,z in enumerate(bank):
        a,x=token(*z)
        if a%2:odd.append(i)
        else:
            k=a//2
            price=x*(1<<k)
            need(price>=B(k))
            single.append((i,k,str(price),B(k)))
    for i,j in combinations_with_replacement(odd,2):
        a,x=token(*bank[i]);b,y=token(*bank[j]);k=(a+b)//2
        price=x*y*(1<<k)
        need(price>=B(k))
        double.append((i,j,k,str(price),B(k)))
    return [('single',single),('double',double)]
def decompose(n,H):
    # Only the proof requires an arbitrary maximum matching. The finite
    # checker uses a memoized recursion retaining a concrete pivot index.
    m=len(H)
    need(all(x.bit_count()in (2,3)and 0<x<1<<n for x in H)and len(set(H))==m)
    private=[[]for i in H];edges=[[]for i in H]
    ids=[tuple(j for j,g in enumerate(H) if g>>i&1)for i in range(n)]
    for p,a in enumerate(ids):
        need(len(a)<=2)
        if len(a)==1:private[a[0]].append(p)
        if len(a)==2:
            v,w=a
            edges[v].append((p,w));edges[w].append((p,v))
    @lru_cache(None)
    def matching(s):
        if not s:return ()
        i=next(selected(s))
        rest=s^(1<<i)
        best=matching(rest)
        for r,j in edges[i]:
            if rest>>j&1:
                u=matching(rest^(1<<j))+((i,j,r),)
                if len(u)>len(best):best=u
        return best
    M=matching((1<<m)-1)
    who={x:i for i,(u,v,t)in enumerate(M)for x in (u,v)}
    chosen=set(t for u,v,t in M)
    lonely=[i for i in range(m)if i not in who]
    extra=[[]for _ in M];stars=[]
    # Augmenting paths for distinct high-degree attachments.
    owner={}
    def inject(u,seen):
        for r,j in edges[u]:
            if j in seen:continue
            seen.add(j)
            if j not in owner or inject(owner[j][0],seen):
                owner[j]=(u,r)
                return True
        return False
    for u in lonely:
        need(all(j in who for t,j in edges[u]))
        if len(edges[u])>=2:need(inject(u,set()))
        elif edges[u]:
            t,j=edges[u][0];extra[who[j]].append((u,j,t))
        else:
            t=private[u][0];chosen.add(t);stars.append((u,(),(t,)))
    for j,(u,t)in owner.items():extra[who[j]].append((u,j,t))
    for (a,b,t),ext in zip(M,extra):
        if not ext:stars.append((a,(b,),(t,)));continue
        center=ext[0][1];need(center in (a,b)and all(c==center for u,c,p in ext))
        leaves=(a^b^center,)+tuple(u for u,c,p in ext)
        points=(t,)+tuple(p for u,c,p in ext)
        chosen.update(points)
        if len(leaves)==3:need(any(len(edges[i])==1 for i in leaves))
        stars.append((center,leaves,points))
    mask=sum(1<<i for i in chosen)
    need(all(mask&g for g in H))
    need(sorted(x for c,b,g in stars for x in (c,)+b)==list(range(m)))
    prod=Q(1);spent=0;classes=[]
    for c,b,g in stars:
        need(H[c]&mask==sum(1<<i for i in g))
        if b:need(len(b)==len(g) and all(H[j]&mask==1<<p for p,j in zip(g,b)))
        q=(H[c].bit_count(),tuple(sorted(H[j].bit_count()for j in b)))
        classes.append(bank.index(q))
        a,x=token(*q)
        spent+=a;prod*=x
    need(spent<=2*n)
    classes+=[0]*(2*n-spent)
    return mask,stars,classes,prod*(1<<n)
def count(n,H,T):
    # T is a transversal. Count exactly those missing sets for which
    # every missing representative is exposed by a zero OR cell.
    k=0
    for s in range(1<<n):
        active=0
        for h in H:
            if h&s==h:active|=h
        if not s&T&~active:k+=1
    return k
def one(n,H):
    mask,stars,classes,lower=decompose(n,H)
    value=count(n,H,mask)
    need(value>=lower>=B(n),n,H,classes,mask,value,lower)
    return value,classes
def graphs(n):
    masks=[i for i in range(1<<n)if i.bit_count()in(2,3)]
    def gen(j,x,y,h):
        yield h
        for t in range(j,len(masks)):
            r=masks[t]
            if not y&r:yield from gen(t+1,x|r,y|(r&x),h+(r,))
    return gen(0,0,0,())
def census(n):
    seen=Counter()
    cases=equal=0;best=1<<n
    for h in graphs(n):
        val,t=one(n,h)
        seen.update(t);best=min(best,val);equal+=val==B(n);cases+=1
    need(best==B(n))
    return dict(n=n,cases=cases,best=best,equal=equal,types=sorted(seen.items()))
def exercise():
    # Construct all star shapes, including the maximal center with
    # three leaves and one degree-one unmatched vertex.
    seen=set()
    for i,(c,b)in enumerate(bank):
        if not c:h=[];n=1
        else:
            h=[(1<<c)-1];n=c
            for j,k in enumerate(b):
                h.append((1<<j)|(((1<<(k-1))-1)<<n));n+=k-1
        value,types=one(n,h);seen.update(types)
        need(i in types,(i,bank[i],types))
    need(len(seen)==17)
    return sorted(seen)
if __name__=='__main__':
    print([len(t)for _,t in costs()],exercise())
    for n in map(int,sys.argv[1:]):print(census(n),flush=True)
