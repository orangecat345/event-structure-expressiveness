"""Inspect how an extra maximal face affects a standard axis."""
from anchors import distinct,SKELETON,ACTIVE,PRE,TER,ORD,physical
from five import survivors,c,lab,witness
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from reference import demand
def remap(x,p):
    return sum(((x>>(2*i))&3)<<(2*p[i]) for i in range(4))
P8={t:tuple(remap(x,t) for x in range(256))for t in [(0,)+v for v in permutations((1,2,3))]}
ORDER={p:set(frozenset(tr[c.named(v,m)]for v in g)for m in range(16) for g in lab.patterns()[0]) for p,tr in P8.items()}
def normalized(A,B):
    for p,t in P8.items():
        if all(any(g<=h for h in A)for g in ORDER[p]):
            inv={u:i for i,u in enumerate(t)}
            return [[{inv[x] for x in h}for h in J] for J in (A,B)]
def selected(i,k):
    vals=[physical(t,k)[1] for t in SKELETON[i]]
    if i in ORD:return [vals[int(len(vals)>1 and i not in (27,30,32,34,35))]]
    if i in TER:return vals[1:]
    return vals
def codes(G,k):
    h=defaultdict(list)
    for i in range(43):
        for j,v in enumerate(selected(i,k)):
            for n,g in enumerate(G):
                if v in g:h[n].append((i,j))
    return sorted({(a,b)for q in h.values()for a,b in combinations(q,2)if a[0]!=b[0] and not distinct((0,selected(a[0],k)[a[1]]),(0,selected(b[0],k)[b[1]]))})
def chartcases():
    for i,A,B in survivors():
        z=normalized(A,B)
        if z is None:
            demand(i in lab.BIDS,'unknown',i)
            continue
        L,U=z
        yield i,L,U

@lru_cache(None)
def safe_options():
    result={}
    for i in ORD:
        if i>=43:continue
        result[i]=[j for j,z in enumerate(SKELETON[i])if all(any(distinct(physical(z,0),physical(t,0))for t in SKELETON[h]) for h in range(43)if h!=i)]
    return result
def newpicks(U,k):
    conflict=lru_cache(None)(lambda p,v: not distinct((0,p),(0,v)) and any(p in g and v in g for g in U))
    old={i:selected(i,k)for i in ACTIVE}
    if any(any(conflict(p,v)for p in old[i]for v in old[j]) for i,j in combinations(ACTIVE,2)):return None
    def walk(unassigned,pts):
        if not unassigned:return pts
        i=min(unassigned,key=lambda i:(len(unassigned[i]),i))
        for x in unassigned[i]:
            if any(conflict(x,p)for v in pts.values() for p in v):continue
            r=walk({a:b for a,b in unassigned.items()if a!=i},{**pts,i:[x]})
            if r:return r
    return walk({i:[physical(SKELETON[i][j],k)[1]for j in opt] for i,opt in safe_options().items()},old)
def extended():
    notes=[]
    for i,A,B in chartcases():
        hit=0
        # Any other normalized pattern must fail on at least one chart.
        raw=next(t for t in ORDER if t==(0,1,2,3))
        for p,mode in ORDER.items():
            if mode!=ORDER[raw]:
                demand(not all(any(g<=h for h in B)for g in mode),'unknown pattern',i,p)
        for k in range(16):
            qq=newpicks(B,k)
            demand(qq is not None and len(qq)==43,'representatives fail',i,k)
            hit+=bool(codes(B,k))
        notes.append((i,hit))
    demand(len(notes)==51,'expansions')
    return dict(count=len(notes),changed=[(i,h)for i,h in notes if h])

if __name__=="__main__":
    print(extended())
