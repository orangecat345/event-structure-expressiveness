"""Extra plane payments and local tests, independent of the upper construction."""
from itertools import product
from functools import lru_cache
from collections import Counter
from cube import edges,bits,profile_cost
from reference import demand
from prices import residual
DIR=(1,2,4)
# (endpoint bit, raw side). The low-only predecessors have multiplicity two.
T=(((0,0),),((0,1),),((1,0),),((1,1),))
P=(((0,0),),((0,0),),((1,0),),((1,0),))
D=(((0,1),(1,0)),((1,1),(0,0)))
ROLES=T+P+D

@lru_cache(None)
def interactions():
    labels=[]
    for a in DIR:
        b,c=sorted(set(DIR)-{a})
        for x,g,h in product(range(2),ROLES,ROLES):
            # For each fixed central terminal x and two varying other
            # blocks, choose routes independently for the two signs.
            probes=[]
            for (y,v),(z,w) in product(g,h):
                probes.append((x*a+y*b+z*c,v*b+w*c))
            labels.append((a,tuple(probes)))
    return labels
def neutrals(M):
    n=0
    for a,paths in interactions():
        n+=int(any(u in M[x] for x,u in paths) and
               any(u+a in M[x] for x,u in paths))
    return n
def check(w):
    demand(w in (5,6),'invalid width',w)
    target={6:418,5:692}[w]
    candidates=[]
    a=residual(8-w,target,22,candidates)
    hist=Counter((v,neutrals(m))for v,m in candidates)
    demand(all(v+n>=target for v,n in hist),'low cost',hist)
    return dict(search=a,examined=sum(hist.values()),minimum_remaining=min(v+n for v,n in hist),
                near_misses=sorted([*k,v] for k,v in hist.items()),lower=125000+target)
if __name__=='__main__':
    for width in (6,5):
        t=check(width)
        print({k:v for k,v in t.items() if k!='near_misses'})
