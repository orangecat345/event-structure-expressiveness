"""Stabilizers of all optimal cyclic extensions at the cheap history price."""
from collections import Counter,defaultdict
from itertools import product
import json
import tables as L
import torsion as T
from basis import need
from starproof import patterns
def apply(g,c,theta):
    p,b=g
    res=[None]*3
    for t,(u,k,r,s) in enumerate(theta,1):
        if b>>t&1:r,s=s,r
        res[p[t]-1]=tuple(c[j]for j in (u,k,r,s))
    return tuple(res)
def audit():
    bins=Counter()
    fixed=defaultdict(Counter)
    for G in patterns():
        A=L.counted(L.order.H,(2,)*4,G)
        options=[L.X.choices(A['table'],i)['choices']for i in range(1,4)]
        orient,=[i for i,w in enumerate(options,1)if len(w)>1]
        retain={p:L.colors(G,p)for p in T.P if p[orient]==orient}
        need(len(retain)==2 and all(all(tuple(L.push(x,p)for x in g)in G for g in G)
             ==(p in retain) for p in T.P),'orientation not recognized')
        for theta in product(*options):
            score=8+sum((u!=r)+(u!=s)for u,k,r,s in theta)
            stab=frozenset(i for i,(p,b) in enumerate(T.U)if p in retain and
                apply((p,b),retain[p],theta)==theta)
            bins[score,len(stab)]+=1
            for j in stab:fixed[j][score]+=1
    allbins=Counter()
    rows=[]
    for H,G in T.enumerate_subgroups().items():
        J=T.projection(H)
        if len(J)>2:
            f={24:1};partition=16 if len(J)==3 else 4
        else:
            f=Counter()
            partition=None
            for R in patterns():
                A=L.counted(L.order.H,(2,)*4,R)
                opt=[L.X.choices(A['table'],i)['choices']for i in range(1,4)]
                t,=[i for i,w in enumerate(opt,1)if len(w)>1]
                if any(p[t]!=t for p in J):continue
                acts=[(T.U[g],L.colors(R,T.U[g][0]))for g in G]
                for theta in product(*opt):
                    if all(apply(g,c,theta)==theta for g,c in acts):
                        f[8+sum((u!=r)+(u!=s)for u,k,r,s in theta)]+=1
            need(f[8]>0,'no best solution')
        k=(len(J),sum(f.values()),f[min(f)])
        allbins[k]+=1
        rows.append(dict(generators=G,history=dict(f),erased_count=partition))
    orbits={}
    for score in (8,9,10):
        numerator=sum(fixed[j][score]for j in range(96))
        direct=sum(n*k for (s,k),n in bins.items()if s==score)
        need(direct==numerator and direct%96==0,'Burnside count')
        orbits[score]=direct//96
    need(sum(bins.values())==2358 and len(rows)==420,'wrong family')
    return dict(by_stabilizer=sorted([s,k,n]for (s,k),n in bins.items()),orbits=orbits,
                per_projection=sorted([a,b,c,n]for (a,b,c),n in allbins.items()),records=rows)
if __name__=='__main__':print(json.dumps(audit(),indent=2))
