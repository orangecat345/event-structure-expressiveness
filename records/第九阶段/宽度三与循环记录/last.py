"""Finite parts of the final width-three bound. See 最后一面.md."""
from itertools import product
from collections import Counter
from profiles import SATS,score
from onefork import aggregate
from reference import demand
from shelter import centres,c
from anchors import SKELETON,PRE,TER,physical,distinct
from corner import SELECT,route,FACES
def maximal():
    def compatible(g):
        return {q for q in range(256)if all(c.agrees(x,q)for x in g)}
    tested=[]
    for i,L,U,w,old in centres():
        shape=[]
        for b in (1,2,4):
            j=w['roles'][b][0]
            demand(compatible(L[j])==L[j],'not physically maximal',i,j)
            shape.append((j,len(L[j])))
        tested.append((i,shape))
    return tested
def transport():
    # At each named fork one route on either side is sufficient.
    from collections import defaultdict
    good=defaultdict(set)
    for k in range(16):
        for row in SELECT:
            b,a,u,v,e=route(row,k)
            if row[0]not in PRE:continue
            w=physical(row[1],k)
            demand(all(any(distinct(w,physical(t,k))for t in h)
                       for j,h in enumerate(FACES)if j!=row[0]),'unsafe source')
            good[u[1]].add(a)
    demand(len(good)==8 and all(h=={0,1}for h in good.values()),'uncovered partners')
    return sorted(good)
def final():
    xs=maximal()
    tags=transport()
    hist,rep=aggregate()
    m,h=min((36*min(50,t[-1])+90*min(t[2],t[5]),t)for t in hist)
    demand(m==936 and sum(hist.values())==189440,'two directed tags')
    # Count the four types first using a common linked endpoint pair.
    low={}
    for s in product(range(1,15),repeat=4):
        n=sum(t not in SATS for t in s)
        f=score(s)[0]
        low[n]=min(low.get(n,f),f)
        demand(f>=16+4*n,'unsaturated location',s)
    exceptions=[]
    for u,v in product((1,2),repeat=2):
        f=u*(v+1)+v*(u+1)
        r=(u+1)*(v+1)-1 if f>4 else 0
        demand(3*r<=5*(f-4),'irregular tariff')
        exceptions.append((u,v,f,r))
    # For a missing high-high corner there are 2+2+3=7 selected
    # tags in the three cells which have positive fees on one endpoint.
    demand(sum((1+a+b)for a,b in product(range(2),repeat=2)if a+b)==7,'seven')
    demand(52-2*16==20 and 52-2*9*5//3==22 and 20*4-2*7==66,'balance')
    demand(38*2516+14*2500+7*(2550-2516)==130846,'second axis')
    return dict(pairs=xs,forks=tags,one_layer=189440,two_faces=m,minimum_profile=rep[h],unsaturated=low,
        irregular=exceptions,penalty_after_losses=66,price_no_small=124800+116*52,
        price_small=130000+m,price_second_axis=130846)
if __name__=='__main__':print(final())
