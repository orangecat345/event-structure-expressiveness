"""Physical role clusters. Terminal pairs share their centre, even before
considering the other roles. Different active cells may compete for slots."""
from power import *
from collections import defaultdict
# label 2*i+1 is the private terminal partner, label 4*(i//2) its centre
L=tuple((2*i-2*(i%2)*(i<4),2*i+1) for i in range(10))
V=tuple(sorted(set(a for p in L for a in p)))
DOMAIN={i:tuple(a for a in range(10)if i in L[a]) for i in V}
def obligations(t):
    per=defaultdict(dict)
    for p in product(V,repeat=3):
        for i in range(3):
            for a in DOMAIN[p[i]]:
                v=frozenset(p[:i]+(x,)+p[i+1:] for x in L[a])
                per[p][v]=-1
    T=tuple(axes(*t))
    for n,((i,j,k),(s,w)) in enumerate(zip(AX,T)):
        for a,b in product(range(10),repeat=2):
            O=ideals(a>=4,b>=4,*forbidden(s,w,a,b)[:2])
            for u in set.intersection(*map(set,O)):
                if u.bit_count()<3:continue
                d=100*n+10*a+b
                for h in V:
                    todo=[]
                    for z in sub(u,4):
                        p=[None]*3
                        p[i],p[j],p[k]=L[a][z>>1],L[b][z&1],h
                        todo.append(tuple(p))
                    v=frozenset(todo)
                    for p in v:per[p][v]=d
    return per
def evaluator(t):
    T=tuple(axes(*t))
    @lru_cache(None)
    def ok(q,u):
        F,_=efficient(T,q)
        return safe(T,q,F,u)
    def test(v):
        # Intersect the available choices of a local block containing every point.
        e=[]
        for i in range(3):
            opts=set.intersection(*(set(DOMAIN[p[i]]) for p in v))
            if not opts:return False
            e.append(opts)
        for q in product(*e):
            u=sum(1<<sum((p[i]&1)<<(2-i)for i in range(3))for p in v)
            if not ok(q,u):return False
        return True
    return test
def hits(t):
    data=obligations(t)
    ok=evaluator(t)
    rows={}
    for p,src in data.items():
        arcs=defaultdict(set)
        for a,b in combinations(src,2):
            if not ok(a|b):arcs[a].add(b)
        for i,u in enumerate(src):
            for v in arcs[u]:
                G=arcs[u]&arcs[v]
                for w in G:
                    for z in G&arcs[w]:
                        S=tuple(sorted({src[x]for x in (u,v,w,z)}-{-1}))
                        rows.setdefault(S,(p,[sorted(s)for s in (u,v,w,z)]))
    return {s:w for s,w in rows.items()if not any(q in rows for i in range(len(s))for q in combinations(s,i))}
