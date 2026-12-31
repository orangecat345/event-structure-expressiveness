"""Use five forced pairs from a 51-face global maximum with a matching chart."""
from corner import SELECT,physical,distinct,route,demand
from catalog import survivors,c,lab
from itertools import permutations,product,combinations
from functools import lru_cache
from collections import Counter,defaultdict
@lru_cache(None)
def paths(perm):
    out=[]
    for row in SELECT[:5]:
        a,l,r,t=row
        def permute(u):return ''.join(u[i]for i in perm)
        word=''.join('dabc'[perm.index('dabc'.index(j))]for j in t)
        allpaths=[]
        for k in range(16):
            tag=k
            for j in word:tag^=1<<'dabc'.index(j)
            u=physical(permute(l),k)[1]
            v=physical(permute(r),k)[1]
            x=physical(permute('1102'),tag)[1]
            b=physical(permute('0210'if a in (21,24,25)else '2021'),tag)[1]
            demand((u^x)==(v^b) and (u&x)==x and (v&b)==b,'common path')
            allpaths.append((u,v,x,b))
        out.append((bool(t),sorted(set(allpaths))))
    return out

def witness(A):
    @lru_cache(None)
    def apart(x,j):return any(not c.agrees(x,v)for v in A[j])
    ne=[{j for j,h in enumerate(A) if j!=i and all(not apart(v,j) for v in g)}
            for i,g in enumerate(A)]
    protected={v:tuple(j for j in range(len(A)) if not apart(v,j)) for v in range(256)}
    ns=sum(bool(t)for t in ne)
    for p in permutations((1,2,3)):
        P=paths((0,)+p)
        needed={x for _,_,x,_ in P[0][1]}
        chosen=[]
        for slot,(predecessor,opts) in enumerate(P):
            selections=defaultdict(dict)
            for u,v,x,b in opts:
                for j in protected[v]:
                    if ne[j] or u not in A[j] or v not in A[j]:continue
                    # No fixed point of H is charged. We need only the entire face.
                    selections[j][x]=(u,v,x,b)
            chosen.append([(i,g)for i,g in selections.items() if set(g)==needed])
        for roles in product(*chosen):
            if len({j for j,h in roles})<5:continue
            for x in needed:
                for i,j in product((0,1,2),(3,4)):
                    demand(not c.agrees(roles[i][1][x][3],roles[j][1][x][3]),'unseparated partners')
            return dict(perm=p,nonisolated=ns,isolated_others=46-ns,roles=roles)
    return None

def chart_data(i,A,B,W):
    groups=[set(c.OCC[h]) for h in c.records()[i]]
    touching={j for k,l in combinations(range(44),2)
        if all(c.agrees(x,y)for x in groups[k] for y in groups[l])for j in (k,l)}
    s=sum(len(g)==1 and j not in touching for j,g in enumerate(groups))+7
    demand(s>=21 and len(touching)<=3,'chart separation',i,s,touching)
    t,u=[W['roles'][j][0]for j in (0,3)]
    demand(not {t,u}&touching and bool(groups[t]&groups[u])
           and len(groups[t])>1 and len(groups[u])>1,'terminal',i)
    demand(W['isolated_others']>=43,'isolation',i)
    return dict(index=i,centres=s,centres_touching=sorted(touching),endpoints=[t,u],
        global_singletons_guaranteed=sum(len(h)==1 for h in B)+7,
        **W)
def check_charts():
    rows=[]
    for i,A,B in survivors():
        W=witness(A)
        demand(W is not None,'no five roles',i)
        rows.append(chart_data(i,A,B,W))
    demand(len(rows)==56,'wrong survivor count')
    hist=Counter(row['isolated_others']for row in rows)
    demand(hist=={43:1,44:6,46:49},'wrong distribution')
    return rows

if __name__=="__main__":
    print("centres",len(check_charts()))
