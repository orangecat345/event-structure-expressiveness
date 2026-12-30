"""Recover finite live strongly connected unit-arc marked graphs.
All graph construction below takes a transition matrix, not a net.
The shortest path reference generator is used for independent tests.
"""
from itertools import product
from blind import require,reduce_system,synthesize


def avoidance(g):
    """Each deleted-column graph must be acyclic. Longest path uses
    one coordinate per counted event, without enumerating paths.
    """
    m=len(g[0])
    pred=[[] for _ in g]
    for u,row in enumerate(g):
        for a,v in enumerate(row):
            if v>=0:pred[v].append((u,a))
    out=[[] for _ in g]
    for i in range(m):
        count=[sum(v>=0 and a!=i for a,v in enumerate(row)) for row in g]
        q=[u for u,h in enumerate(count) if not h]
        cost=[[0]*m for _ in g]
        for v in q:
            for u,a in pred[v]:
                if a==i:continue
                count[u]-=1
                if not count[u]:q.append(u)
                r,t=cost[u],cost[v]
                for b in range(m):
                    val=t[b]+(a==b)
                    if val>r[b]:r[b]=val
        require(len(q)==len(g),'cycle avoiding column '+str(i))
        for u,row in enumerate(cost):out[u].append(tuple(row))
    return [tuple(z) for z in out]


def validate(d):
    m=len(d)
    require(m>=2 and all(len(r)==m and all(type(a) is int and a>=0 for a in r)
                         for r in d),'finite distances')
    for i,j in product(range(m),repeat=2):
        require((d[i][i]==0 if i==j else d[i][j]+d[j][i]>0),'zero cycle')
        require(all(d[i][j]<=d[i][k]+d[k][j] for k in range(m)),'not a distance')


def covers(d):
    return [(i,j,c) for i,row in enumerate(d) for j,c in enumerate(row)
            if i!=j and all(c<d[i][k]+d[k][j] for k in range(len(d)) if k!=i and k!=j)]


def recognize(raw,detail=False):
    g,ids=reduce_system(raw)
    val=avoidance(g)
    d=val[0]
    validate(d)
    m=len(d)
    require(len(set(val))==len(g),'some residuals have identical avoidance counts')
    for u,row in enumerate(g):
        for a,v in enumerate(row):
            require((v>=0)==all(val[u][i][a]>0 for i in range(m) if i!=a),
                    'unexplained permission at row '+str(u))
            if v<0:continue
            require(all(val[v][i][j]==val[u][i][j]+(i==a)-(j==a)
                        for i in range(m) for j in range(m)),'increment law')
    edges=covers(d)
    required={(a,j) for row in g for a,v in enumerate(row) if v>=0
              for j,w in enumerate(row) if j!=a and w<0 and g[v][j]>=0}
    require(required=={(i,j) for i,j,_ in edges},'essential edge mismatch')
    require(shortest(m,edges)==d,'minimal graph does not restore all distances')
    result=dict(distances=d,edges=edges,capacity=[w+d[j][i] for i,j,w in edges])
    if detail:result.update(profiles=val,classes=ids)
    return result


def read_signs(output):
    """After unrestricted synthesis, test whether each minimum table
    has complementary singleton enabling patterns. '-' means inverted.
    """
    if 'collision' in output:return None
    signs=[]
    for row in output['outputs']:
        j=row['column']
        if len(row['alternatives'])!=1:return None
        alt=row['alternatives'][0]
        on=alt['on']
        if len(on)!=2 or on[0]^on[1]!=(1<<j)+sum(1<<i for i in alt['read']):return None
        enable_zero=next(z for z in on if not z>>j&1)
        signs.extend((i,j,1-(enable_zero>>i&1)) for i in alt['read'])
    return sorted(signs)


def shortest(m,edges):
    d=[[None]*m for _ in range(m)]
    for i in range(m):d[i][i]=0
    for i,j,w in edges:
        if d[i][j] is None or w<d[i][j]:d[i][j]=w
    for k in range(m):
        for i in range(m):
            if d[i][k] is None:continue
            for j in range(m):
                if d[k][j] is None:continue
                f=d[i][k]+d[k][j]
                if d[i][j] is None or f<d[i][j]:d[i][j]=f
    return tuple(map(tuple,d))


def feasible(c,d):
    return all(c[j]-c[i]<=w for i,row in enumerate(d) for j,w in enumerate(row))


def materialize(m,edges,limit=20000):
    """Independent place-marking interpreter, with no counter or path table."""
    start=tuple(w for i,j,w in edges)
    todo=[start]
    ids={start:0}
    g=[]
    for mark in todo:
        row=[-1]*m
        for a in range(m):
            if any(j==a and mark[k]==0 for k,(i,j,w) in enumerate(edges)):continue
            t=tuple(mark[k]+int(i==a)-int(j==a) for k,(i,j,w) in enumerate(edges))
            if t not in ids:
                require(len(todo)<limit,'marking cap, no conclusion')
                ids[t]=len(todo)
                todo.append(t)
            row[a]=ids[t]
        g.append(row)
    return g


def verify_edges(d):
    """Construct the enabling witness for every irredundant place."""
    m=len(d)
    result=[]
    for i,j,w in covers(d):
        c=1+max(row[j] for row in d)
        enabled=[c+int(k!=j)-d[k][j] for k in range(m)]
        blocked=enabled.copy()
        blocked[i]-=1
        target=enabled.copy()
        target[j]+=1
        before=blocked.copy()
        before[j]+=1
        require(feasible(blocked,d) and feasible(enabled,d) and feasible(target,d)
                and not feasible(before,d),'necessity witness')
        result.append(dict(u=i,v=j,blocked=blocked,enabled=enabled))
    return result


def potential(m,edges):
    """Difference constraints with an implicit zero edge to every vertex."""
    z=[0]*m
    for _ in range(m):
        changed=False
        for i,j,w in edges:
            if z[j]>z[i]+w:
                z[j]=z[i]+w
                changed=True
        if not changed:
            low=min(z)
            return [e-low for e in z]
    return None


def tightened(m,edges,cut,radix):
    """Subtract radix from arcs entering the cut.
    Return an integral feasible potential, or None for a negative cycle.
    """
    return potential(m,[(i,j,w-(radix if cut>>j&1 and not cut>>i&1 else 0))
                        for i,j,w in edges])


def extension(d,values):
    """Extend a feasible restriction of an integral distance potential."""
    z=[min(y+d[i][j] for i,y in values.items()) for j in range(len(d))]
    require(feasible(z,d) and all(z[i]==y for i,y in values.items()),'extension')
    return z


def clash(d,j,read,radix):
    """Can two feasible vectors agree modulo radix on the read set,
    yet disagree on the enablement of j? j is read for free. All cover
    predecessors are required here (their necessity has separate witnesses).
    """
    m=len(d)
    pred={i for i,b,_ in covers(d) if b==j}
    require(pred<=set(read) and j not in read and radix>=2,'missing structural dependency')
    rs=[j]+sorted(read)
    for mask in range(2,1<<len(rs),2):
        candidates=[t for t,i in enumerate(rs) if i in pred and mask>>t&1]
        if not candidates:continue
        a=[(u,v,d[i][k]-(radix if mask>>v&1 and not mask>>u&1 else 0)
                        -int(k==j and i in pred and not mask>>u&1))
           for u,i in enumerate(rs) for v,k in enumerate(rs) if u!=v]
        for t in candidates:
            # The reverse edge forces equality on i -> j at the lower vector.
            z=potential(len(rs),a+[(0,t,-d[rs[t]][j])])
            if z is None:continue
            x=extension(d,dict(zip(rs,z)))
            y=extension(d,{i:z[u]+radix*(mask>>u&1) for u,i in enumerate(rs)})
            def enabled(v):
                return all(v[j]-v[i]<d[i][j] for i in range(m) if i!=j)
            require(not enabled(x) and enabled(y) and all((x[i]-y[i])%radix==0 for i in rs),
                    'invalid indistinguishable pair')
            return dict(off=x,on=y)
    return None


def wire_cost(d,radix):
    """All minimum external read sets for uniform q-ary wrapping
    counters, derived without constructing a reachable-state graph.
    """
    from itertools import combinations
    m=len(d)
    require(2<=m<=14 and radix>=2,'support-search cap')
    result=[]
    for j in range(m):
        pred={i for i,b,_ in covers(d) if b==j}
        rest=sorted(set(range(m))-pred-{j})
        winners=[]
        for n in range(len(rest)+1):
            for extra in combinations(rest,n):
                read=sorted(pred|set(extra))
                if clash(d,j,read,radix) is None:winners.append(read)
            if winners:break
        if not winners:return None
        result.append(winners)
    return result


def modulus(d,detail=False):
    """Smallest common wrapping counter alphabet. Complements are
    equivalent, so fix vertex zero outside every cut.
    """
    m=len(d)
    edges=covers(d)
    require(2<=m<=18,'cut enumeration cap')
    best=0
    cert=None
    allcuts=0
    for cut in range(2,1<<m,2):
        allcuts+=1
        hi=min(d[i][j]+d[j][i] for j in range(m) if cut>>j&1 for i in range(m)
               if not cut>>i&1)
        if hi<=best:continue
        lo=1
        while lo<hi:
            mid=(hi+lo+1)//2
            if tightened(m,edges,cut,mid) is not None:lo=mid
            else:hi=mid-1
        if lo>best:
            best=lo
            c=tightened(m,edges,cut,lo)
            require(c is not None,'no cut witness')
            t=[a+best*(cut>>i&1) for i,a in enumerate(c)]
            require(feasible(c,d) and feasible(t,d),'bad cut realization')
            cert=dict(cut=cut,small=c,large=t)
    ans=dict(minimum=best+1,cuts=allcuts)
    if detail:ans.update(witness=cert)
    return ans


def check(raw,detail=False,precomputed=None):
    info=recognize(raw,detail)
    d=info['distances']
    gates=synthesize(raw,detail) if precomputed is None else precomputed
    graph=read_signs(gates)
    safe=all(c==1 for c in info['capacity'])
    require((graph is not None)==safe,'phase-guard criterion')
    if safe:
        require(graph==info['edges'] and gates['cost']==len(graph),'nonminimal recovery')
    mu=modulus(d,detail)
    require(('collision' not in gates)==(mu['minimum']==2),'phase-code criterion')
    out=dict(rows=gates['rows'],arcs=len(info['edges']),safe=safe,modulus=mu,
             multi_input=[j for j in range(len(d)) if sum(1 for _,a,_ in info['edges'] if a==j)>1])
    if detail:
        out.update(marked_graph=info,raw_tables=gates,signs=graph,essential=verify_edges(d))
    return out

