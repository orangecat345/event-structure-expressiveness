"""Integer-only checker for the all-standard lower bound.
Run independent.cpp with a temporary path, then pass that path as argument.
Neither a SAT nor a linear-programming solver is called here.
"""
from localgrid import *
from orbits import catalogue, HERE
from joint import obligations,evaluator
from anchors import SKELETON,ORD,physical,distinct
from linecost import unit_cost
from inherit import check as coherence
from pathlib import Path
import json,sys

def ordinary():
    V=sorted(i for i in ORD if len(SKELETON[i])==1)
    U=sorted(ORD-set(V))
    demand(len(U)==19 and len(V)==21,'passive roles')
    separated=lru_cache(None)(distinct)
    for k in range(16):
        fam=[[physical(a,k)for a in g]for g in SKELETON]
        picked=[(i,fam[i][int(i not in (27,30,32,34,35))])for i in U]
        demand(all(separated(x,y) for (_,x),(_,y)in combinations(picked,2)),'unseparated U')
        for i,p in picked+[(i,fam[i][0])for i in V]:
            for j,h in enumerate(fam):
                if j!=i:demand(any(separated(p,x)for x in h),'wrong anchor')
        for i in V:
            for j,h in enumerate(fam):
                if i!=j:demand(all(separated(fam[i][0],x)for x in h),'singleton isolation')
        levels=defaultdict(set)
        for g in fam[:43]:
            for p in g:levels[(p[1]&3).bit_count()].add(p)
        demand(all(separated(x,y)for S in levels.values()for x,y in combinations(S,2)),'packing levels')
    return dict(V=V,U=U)
def projected(T):
    pp=[]
    for a,w in T:
        p={}
        for i,j in product(range(10),repeat=2):
            u,v,_=forbidden(a,w,i,j)
            p[i,j]=cell(i>=4,j>=4,u,v)
        pp.append(p)
    return sum(max(pp[d][Q[i],Q[j]]for d,(i,j,k)in enumerate(AX))for Q in product(range(10),repeat=3))
def clique(T,q):
    F,O=efficient(T,q)
    for U in product(*O):
        for p in CUBE:
            req=probes(q,p,U)
            if any(all(not safe(T,q,F,a|b)for a,b in combinations(C,2)) for C in combinations(req,4)):break
        else:return False
    return True
def local(t,cert):
    T=tuple(axes(*t))
    used=set()
    for q in cert:
        demand(len(q)==3 and all(0<=i<10 for i in q),'invalid triple')
        keys={(l,q[i],q[j])for l,(i,j,k) in enumerate(AX)}
        demand(not keys&used,'line price reused')
        used|=keys
        demand(clique(T,tuple(q)),'no clique',t,q)
def joint(t,cert):
    per=obligations(t)
    test=evaluator(t)
    used=set()
    for cols,(p,S) in cert:
        cuts=[frozenset(map(tuple,z))for z in S]
        demand(len(cuts)==4 and len(set(cuts))==4 and all(tuple(p)in a for a in cuts),'corners')
        tags={per[tuple(p)][a]for a in cuts}-{-1}
        demand(tags==set(cols) and tags and not tags&used,'conflict mismatch',tags)
        used.update(tags)
        demand(all(not test(a|b) for a,b in combinations(cuts,2)),'allowed merger')
def verify(table=HERE/'scratch'/'all134.txt'):
    anc=ordinary()
    align=coherence()
    proof=json.loads((HERE/'evidence'/'obstructions.json').read_text('utf8'))
    rec=list(catalogue(Path(table)))
    demand(len(rec)==len(proof)==285 and sum(o for t,o,d in rec)==11417,'missing orbit')
    hist=Counter();detail=[];n=0
    for ix,((t,size,d),info) in enumerate(zip(rec,proof)):
        demand(t==tuple(map(tuple,info['t'])) and info['size']==size and d==tuple(info['raw']),'bad key')
        m=info['mode']
        demand(m in ('joint','local'),'mode')
        (joint if m=='joint' else local)(t,info['cert'])
        n+=len(info['cert'])
        upgraded=d[1]+len(info['cert'])
        # Pair fee on each private slice, followed by the max of the three.
        b=125000+(130*upgraded+2)//3
        if b>130832:
            hist['coarse']+=1;continue
        b=125000+40*upgraded+projected(tuple(axes(*t)))
        if b>130832:
            hist['projected']+=1;continue
        g,r=unit_cost(t)
        b=124000+40*upgraded+g
        detail.append([ix,upgraded,g,b,dict(r)])
        demand(b>130832,'insufficient',ix,b)
        hist['cubes']+=1
    return dict(roles=anc,link=align,orbits=len(rec),obstructions=n,first_pass=hist,
                narrow=detail,strict_lower=130833)
if __name__=='__main__':print(json.dumps(verify(*sys.argv[1:]),sort_keys=True))
