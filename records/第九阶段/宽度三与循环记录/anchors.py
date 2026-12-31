"""Named incidence data for the three-copy lower bounds. Python 3.10+."""
from itertools import product
from collections import Counter,defaultdict
from functools import lru_cache
import json
from corner import FACES,SELECT,OTHER,ACTIVE,PRE,TER,physical,distinct,route,demand

DUAL={31,33}
ORD=set(range(50))-ACTIVE
UNSAFE={8,11,14,15,16,17,26,27}
LINKS=((197,58),(198,57),(201,54),(202,53))
PARENT={19:20,21:24,28:31,29:33}
ROUTE={r[0]:r for r in SELECT}
SKELETON=[list(row)for row in FACES]
for i,src,partner,_ in SELECT:
    SKELETON[i]=[src,partner]
def links():
    hist=defaultdict(Counter)
    align=defaultdict(set)
    for k in range(16):
        for row in SELECT+OTHER:
            kind,sign,u,v,word=route(row,k)
            c=next(j for j,t in enumerate(LINKS) if t[kind]==u[1])
            hist[row][c]+=1
            align[row[0],k].add((c,kind^sign))
    demand(all(v==dict.fromkeys(range(4),4)for v in hist.values()),'linked counts')
    demand(all(len(s)==1 for s in align.values()),'inconsistent normalized orientation')
    demand(len(hist)==12 and len(align)==160,'incidence')
    for s in (0,1):
        blocks=[i for i in ACTIVE if next(iter(align[i,0]))[1]==s]
        tt=Counter()
        for i in blocks:
            sides=tuple(sorted(route(r,0)[1]for r in SELECT+OTHER if r[0]==i))
            tt[sides,1 if i in TER else 2]+=1
        demand(tt=={((0,),1):1,((1,),1):1,((0,),2):2,((0,1),2):1},'roles',tt)
    for t,p in PARENT.items():
        image=[]
        for k in range(16):
            _,_,u,v,w=route(ROUTE[p],k)
            z=k
            for j in w:z^=1<<(j//2)
            demand([u,v]==[physical(a,z)for a in SKELETON[t]],'parent',k,t)
            image.append(z)
        demand(sorted(image)==list(range(16)),'chart permutation')
    return dict(linked_endpoints=LINKS,incidences=len(hist)*16,blocks=len(align),parents=PARENT)

def check():
    a=links()
    sep=lru_cache(None)(distinct)
    checks=0
    for k in range(16):
        fam=[[physical(x,k)for x in h]for h in SKELETON]
        unsafe=set()
        for i,b in enumerate(fam):
            private=[1] if i in TER else list(range(len(b)))
            safe=0
            for j in private:
                p=b[j]
                rejects=0
                for h,L in enumerate(fam):
                    if i==h: continue
                    demand(p not in L,'point is shared',i,j,h)
                    checks+=1
                    if any(sep(p,q) for q in L):
                        rejects+=1
                    else:
                        demand(i in ORD and h not in ORD|DUAL,'unsafe incidence',i,j,h)
                        unsafe.add(i)
                safe+=int(rejects==49)
            demand(safe>0,'no protected point',i)
        demand(unsafe==UNSAFE,'exceptions',unsafe)
        # Distinct entire blocks must separate even for diagonal support.
        # Test all points, including non-private central forks, against O,D.
        for t in TER:
            center=fam[t][0]
            for h,L in enumerate(fam):
                demand(center in L or any(sep(center,q) for q in L),'central mixing',t,h)
        for h in ORD|DUAL:
            for i in set(range(50))-{h}:
                for p in fam[i]:
                    if p not in fam[h]:
                        demand(any(sep(p,q)for q in fam[h]),'not maximal',i,h)
    return {**a,'ordinary':len(ORD),'terminals':len(TER),'predecessors':len(PRE),
            'private_point_checks':checks,'unsafe_ordinary_indices':sorted(UNSAFE)}
if __name__=='__main__':print(json.dumps(check(),indent=2))
