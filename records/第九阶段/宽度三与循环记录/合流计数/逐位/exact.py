"""Exact small-frontier computation by coordinate symmetry and partition
refinement. Independently generates the XOR row spaces by pivot reduction.
Neither a disjointness hypothesis nor a prespecified circuit family is used.
"""
from binary import *
from join import simulate
def reduce(rows,m):
    for v in rows:m=min(m,m^v)
    if not m:return rows
    return tuple(sorted([min(v,v^m)for v in rows]+[m],reverse=True))
def swap(rows,i):
    left=1<<i;right=left*2
    z=()
    for v in rows:
        if bool(v&left)!=bool(v&right):v^=left|right
        z=reduce(z,v)
    return z
def spaces(n,w):
    parts={():()}
    stack=[()]
    basis=[v for v in range(1,1<<n)if v.bit_count()<=w]
    while stack:
        rows=stack.pop()
        for v in basis:
            t=reduce(rows,v)
            if t not in parts:
                parts[t]=parts[rows]+(v,)
                stack.append(t)
    seen=set();reps=[]
    for rows in sorted(parts):
        if rows in seen:continue
        orbit={rows};stack=[rows]
        while stack:
            t=stack.pop()
            for i in range(n-1):
                u=swap(t,i)
                if u not in orbit:
                    need(u in parts and u not in seen)
                    orbit.add(u);stack.append(u)
        seen.update(orbit)
        reps.append((rows,parts[rows],len(orbit)))
    need(seen==set(parts))
    return reps,len(seen)
def as_cells(arch):
    for tag,m in arch:
        ids=tuple(selected(m))
        f=tuple(s.bit_count()%2 if tag=='x'else int(bool(s)) for s in range(1<<len(ids)))
        yield ids,f
def visits(n,w,lamp,reps=None,cap=100000000,debug=False,force=True):
    import time
    start=time.monotonic()
    if reps is None:reps,num=spaces(n,w)
    else:num=sum(x[-1]for x in reps)
    size=1<<n;full=size-1
    ors=[u for u in range(size)if 2<=u.bit_count()<=w]
    choices=sum(1<<q for q in range(len(ors)))
    zeros=[sum(1<<s for s in range(size)if not s&m)for m in ors]
    inside={s:sum(1<<i for i,m in enumerate(ors)if s&m==m)for s in range(size)}
    seen={};hist=[];startbits=n if lamp else n-1
    def bound(fee):
        return min([k for j,(k,_)in seen.items()if j<=fee]+[1<<n|1])
    def submit(cells,nstates):
        fee=len(cells)
        need(fee>=startbits)
        if fee not in seen or nstates<seen[fee][0]:
            seen[fee]=(nstates,cells)
    initial=network(n,w,lamp)
    submit(initial,len(set(code(initial,s)for s in range(size))))
    if not lamp:
        after=network(n,w,True)
        submit(after,len(set(code(after,s)for s in range(size))))
    total=0
    for ix,(rows,basis,orbit)in enumerate(reps):
        base=[('x',m)for m in basis]
        q={}
        for s in range(size):
            z=code(base,s)
            q[z]=q.get(z,0)|1<<s
        need(len(q)==1<<len(rows))
        # Equality of two XOR signatures means their symmetric difference
        # is an element of the zero fibre. Detect at the last missing i.
        ker=q[0]^1
        if lamp:ob={inside[s]for s in selected(ker)}
        else:ob={inside[s|1<<i]for s in selected(ker)for i in selected(full^s)}
        # If a difference S in the kernel is not hit by an OR inside S,
        # each outsider i needs an OR touching S and only i outside it.
        # With S absent these read all outsiders, giving 2^(n-|S|) codes.
        # The initial feasible circuit pays the minimum number of bits.
        if force and not lamp:
            target=bound(startbits)
            ob.update(inside[s]for s in selected(ker)if 1<<(n-s.bit_count())>=target)
        minimal=[]
        for x in sorted(ob,key=lambda v:(v.bit_count(),v)):
            if not any(x&v==v for v in minimal):minimal.append(x)
        freq=Counter()
        hit=[sum(1<<j for j,x in enumerate(minimal)if x>>v&1)for v in range(len(ors))]
        # Partition the extension space by the first cell selected for
        # this obligation. Do not forbid smaller cells from unrelated rows.
        def visit(groups,open_orders,allow,extra):
            nonlocal total
            total+=1
            if total>cap:raise ValueError('work cap',n,w,lamp,ix)
            price=len(basis)+len(extra)
            if not open_orders:
                freq['done']+=1
                submit(base+[('o',ors[i])for i in extra],len(groups))
                return
            limit=bound(max(startbits,price+1))
            if len(groups)+1>=limit:freq['price']+=1;return
            # At least one new split is compulsory at any pending order.
            smallest=len(ors)+1;row=0
            for j in selected(open_orders):
                x=minimal[j]&allow
                c=x.bit_count()
                if not c:freq['blocked']+=1;return
                if c<smallest:
                    smallest=c;row=x
                    if c==1:break
            for i in selected(row):
                allow^=1<<i
                key=zeros[i]
                e=[]
                for v in groups:
                    z=v&key
                    if z and z!=v:e.append(z);e.append(v^z)
                    else:e.append(v)
                need(len(e)>len(groups),'missing distinction')
                visit(e,open_orders&~hit[i],allow,extra+(i,))
        prior=total
        visit(list(q.values()),(1<<len(minimal))-1,choices,())
        hist.append([basis,orbit,len(minimal),total-prior,dict(freq)])
        if debug and ix%15==0:print('progress',ix,len(reps),total,sorted((a,b[0])for a,b in seen.items()),round(time.monotonic()-start,1),flush=True)
    frontier=[];bestk=1<<n|1
    for j,(k,proposal)in sorted(seen.items()):
        if k>=bestk:continue
        bestk=k
        v=simulate(n,list(as_cells(proposal)),lamp)
        need(v['states']==k and v['bits']==j and v['max_writers']<=w)
        frontier.append(dict(L=j,K=k,rows=proposal))
    need(frontier and (frontier[0]['L'],frontier[0]['K'])==budget(n,w,lamp))
    return dict(n=n,width=w,lamp=lamp,spaces=num,orbits=len(reps),nodes=total,pareto=frontier,hist=hist)
if __name__=='__main__':
    n,w=map(int,sys.argv[1:3])
    t,num=spaces(n,w);print('spaces',len(t),num,flush=True)
    for k in (True,False):
        z=visits(n,w,k,t,debug=True)
        print(z['nodes'],z['pareto'],flush=True)
