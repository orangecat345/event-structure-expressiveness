"""Lift the cheapest two-axis faces at each private position; at the all-7
profile a terminal pair is also constrained by its upstream rectangle.
"""
from collections import Counter
from functools import lru_cache
from itertools import product,combinations
from power import NORMAL,axes,efficient,AX,reqs,mincount,probes_private,indices
from thin import SHORT,ALL
from reference import demand
from inherit import ARROWS
from localgrid import lift

T=tuple(axes(*NORMAL))
def orientation(a):
    return int(a in (1,3,6,7,9))

def family(q):
    F,O=efficient(T,q)
    demand(all(len(opt)==1 for opt in O),'non-unique ideal')
    U=tuple(opt[0] for opt in O)
    for d,(i,j,k)in enumerate(AX):
        if not orientation(q[i]) and not orientation(q[j]) and q[i]>=4 and q[j]>=4:
            demand(U[d]==(15,),'not a parent rectangle')
        demand(all(m in (3,5,10,12,14,15) for m in U[d]),'unexpected grouped lines')
    return F,U

def parent(n,a,small):
    # A low single-route parent at index 5 is aligned on the short X.
    if a==0:return 5 if small and n==0 else 4
    demand(a==2 and (not small or n!=0),'unknown terminal')
    return 8

@lru_cache(None)
def cell(q,small):
    F,U=family(q)
    direct=mincount(T,q,F,probes_private(U,q,0))
    ideal=mincount(T,q,F,probes_private(U,q,7))
    strong=ideal
    source=-1
    if not any(map(orientation,q)) and sum(n<4 for n in q)==2:
        d=next(d for d,(i,j,k)in enumerate(AX)if q[i]<4 and q[j]<4)
        i,j,k=AX[d]
        a,b=parent(i,q[i],small),parent(j,q[j],small)
        for axis,u,v in ((i,a,q[i]),(j,b,q[j])):
            if not small or axis:
                demand(any(t==v for t,f,w in ARROWS[u]),'parent route')
        image=list(q);image[i]=a;image[j]=b
        source=100*d+10*a+b
        demand(family(tuple(image))[1][d]==(15,),'not forced')
        P=list(U);P[d]=(15,)
        strong=mincount(T,q,F,probes_private(P,q,7))
    demand(1<=direct<=ideal<=strong<1000,'cover failed',q)
    return direct,ideal,strong,source

@lru_cache(None)
def verify(small=False):
    hist=Counter();loss=Counter();parent_loss=Counter()
    for q in product(SHORT if small else ALL,ALL,ALL):
        a,b,c,src=cell(q,small)
        hist['cells']+=1;hist['lines']+=a-1;hist['lift']+=b-1
        hist['parent']+=c-1
        # If an incident pair is non-ideal, discard the entire
        # improvement c-a there (also the gain from a forced parent).
        # An off-cell parent loss then costs at most another four.
        for k in indices(q):loss[k]+=c-a
        if src>=0:parent_loss[src]+=c-b
    demand(max(loss.values())<=10 and max(parent_loss.values())<=4,'charge overflow')
    demand(hist['lines']==(493 if small else 1221) and hist['lift']==(567 if small else 1351)
            and hist['parent']==(591 if small else 1399),'unexpected optimum',hist)
    return dict(**hist,incident_loss=max(loss.values()),parent_loss=max(parent_loss.values()))
if __name__=='__main__':print(verify(),verify(True))
