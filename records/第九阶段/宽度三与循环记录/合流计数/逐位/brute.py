"""Independent finite search. XOR cells are reduced only by equality of
their kernels. OR cells may overlap arbitrarily. The search does not
assume any disjoint supports or any normal form for optimal solutions.
"""
from binary import *
def subspaces(n,w):
    allx=range(1<<n)
    dot={a:sum(1<<x for x in allx if (a&x).bit_count()%2==0)for a in allx if 0<a.bit_count()<=w}
    tables={(1<<(1<<n))-1:()}
    level=[next(iter(tables))]
    for r in range(n):
        nxt=[]
        for vin in level:
            for m,z in dot.items():
                u=vin&z
                if u not in tables:
                    tables[u]=tables[vin]+(m,)
                    nxt.append(u)
        level=nxt
    return tables
def solve(n,w,lamp,limit=None,all_spaces=None,cap=10000000):
    if limit is None:limit=n-int(not lamp)
    if all_spaces is None:all_spaces=subspaces(n,w)
    allx=range(1<<n);top=(1<<n)-1
    extra=[a for a in allx if 2<=a.bit_count()<=w]
    filters={x:sum(1<<i for i,e in enumerate(extra)if e&x==e)for x in allx}
    best=1<<n;sample=None;works=states=probes=trees=0;fees=Counter()
    for mask,parity in all_spaces.items():
        r=len(parity)
        if r>limit:continue
        if 1<<r>best:continue
        # Compare the full set with a nonempty set of missing arrivals,
        # or compare a set missing only i with one missing i and X.
        if lamp:opts={filters[x]for x in selected(mask)if x}
        else:opts={filters[x|(1<<i)]for x in selected(mask)if x for i in selected(x^top)}
        if 0 in opts:continue
        small=[]
        for h in sorted(opts,key=lambda h:(h.bit_count(),h)):
            if not any(b&h==b for b in small):small.append(h)
        states+=1
        base=None
        def visit(needhave,free,used):
            nonlocal sample,best,works,probes,base,trees
            trees+=1
            if trees>cap:raise ValueError('configured branch limit',n,w,lamp)
            if not needhave:
                works+=1
                k=r+len(used)
                fees[k]+=1
                if base is None:base=[code([('x',m)for m in parity],x)for x in allx]
                seen=set()
                for x,z in enumerate(base):
                    probes+=1
                    for t in used:z=(z<<1)|bool(x&t)
                    seen.add(z)
                    if len(seen)>best:return
                if len(seen)<best or sample is None:
                    best=len(seen);sample=[parity,used]
                return
            if r+len(used)>=limit:return
            a=min((g&free for g in needhave),key=int.bit_count)
            for i in selected(a):
                free^=1<<i
                visit([g for g in needhave if not g>>i&1],free,used+(extra[i],))
        visit(small,(1<<len(extra))-1,())
    need(sample is not None)
    return dict(n=n,w=w,lamp=lamp,cap=limit,kernels=len(all_spaces),entered=states,nodes=trees,checks=works,
        bits=fees,probes=probes,minimum=best,example=sample)
if __name__=='__main__':
    n,w=map(int,sys.argv[1:3])
    q=subspaces(n,w)
    for a in (False,True):
        print(solve(n,w,a,int(sys.argv[3])if len(sys.argv)>3 else None,q),flush=True)
