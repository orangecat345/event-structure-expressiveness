"""All three-copy prices when any subset of each registration word is reported.
Uses no optimizer. End-to-end controller replay is in replay.cpp and verify.py.
"""
from itertools import product,permutations,combinations
from collections import Counter
from functools import lru_cache
import json
from mixed import base,balanced,paircap,H,target,threshold,indexed,margin,bound
from reference import HERE,demand
from grids import EXTRA,TRIPLE
from light import TEMPLATES,roles,limit,check as lightweight,bound as low_bound
from thin import SHORT,ALL,cube
from linecost import unit_cost,NORMAL
from check_surface import local,joint
from joint import L,obligations,evaluator
from localgrid import AX,forbidden,cell
import normal

def modified(h):
    y,z,x=sorted(h)
    return 3425+13*(y+z)+39*x+(50+y)*(50+z)

def best(h):
    return min((paircap(h,16),'pair'),(balanced(h),'standard'),(modified(h),'restricted'))

def price(h,w):
    demand(len(h)==3 and all(x in (0,2,4,6)for x in h)and w>=1,'observation cost')
    if w==1:return (52+h[0])*(52+h[1])*(52+h[2])
    if w==2:return base(h)+paircap(h,78)
    if w==3:return base(h)+best(h)[0]
    return base(h)+EXTRA.get(w,0)

def lookup(masks,w):
    h=tuple(2*int(x).bit_count()for x in masks)
    return price(h,w)

def check_cert(t,kind,items,short=False):
    if kind=='local':
        if short:demand(all(r[0]in SHORT for r in items),'wrong primary role')
        local(t,items)
        return
    demand(kind in ('joint','forbidden'),'proof type')
    if short:
        allowed={n for a in SHORT for n in L[a]}
        for costs,(p,cuts)in items:
            demand(p[0] in allowed and all(q[0]in allowed for f in cuts for q in f),'extraneous role')
            demand(all(v>=200 or (v%100)//10 in SHORT for v in costs),'extraneous tag')
    if kind=='joint':
        joint(t,items)
        return
    demand(len(items)==1 and not items[0][0],'unexpected conditional conflict')
    p,cuts=items[0][1]
    lookup=obligations(t)[tuple(p)]
    test=evaluator(t)
    sets=[frozenset(map(tuple,z)) for z in cuts]
    demand(len(set(sets))==len(sets)==4 and all(lookup[u]==-1 and tuple(p)in u for u in sets),
           'not four independent obligations')
    demand(all(not test(a|b)for a,b in combinations(sets,2)),'false obstruction')

def standard(path):
    grant=json.loads((HERE/'evidence'/'weighted.json').read_bytes())
    proof=iter(grant['standard'])
    hist=Counter();total=0;full=0;deep=[];std0=[]
    demand(threshold()==147,'fee cutoff')
    for i,t,f,pr in indexed(path):
        full+=1
        def extra(k,interior=0):
            v=sum(f)+k
            std0.append(40*v+max(pr,(10*v+2)//3,interior))
        if bound(f,0,pr)[0]>=0:
            extra(0)
            hist['direct']+=1;continue
        ix,g,mode,cert,a=next(proof)
        demand(i==ix and t==tuple(map(tuple,g)),'mismatched orbit')
        check_cert(t,mode,cert)
        p=len(cert);total+=p
        if bound(f,p,pr)[0]>=0:
            extra(p)
            hist['conflict']+=1;continue
        b=unit_cost(t)[0]-1000
        demand(a==b,'cell price')
        extra(p,normal.verify(False)['parent'] if t==NORMAL else b)
        if margin(f,p,b)[0]>=0:
            hist['cube']+=1;deep.append((i,f,p,b));continue
        if i==0:
            demand(len(grant['avoid'])==3 and f==[30,30,30] and p==39,'weighted conflict')
            for k,rows in enumerate(grant['avoid']):
                demand(len(rows)==10 and all(n//100!=k for terms,_ in rows for n in terms),'wrong exclusion')
                check_cert(t,'joint',rows)
            for u,v,w in H:
                demand((120+u+v+w)*30+(40+u)*p+10*(v-u)+b>=target((u,v,w)),'weighted sum')
            hist['weighted']+=1
        else:
            demand(t==NORMAL and not cert and f==[39]*3,'no final reduction')
            terms=normal.verify(False)
            demand(margin(f,0,terms['parent'])[0]>=0,'standard expense')
            hist['parents']+=1
        deep.append((i,f,p,b))
    demand(full==762 and next(proof,None)is None and hist['weighted']==hist['parents']==1,'incomplete list')
    demand(len(std0)==full and min(std0)==6079,'standard-only bound')
    return dict(orbits=full,standard_only=125000+min(std0),disjoint=total,additional_separate=30,branches=hist,details=deep,
                normal=normal.verify(False))

def short():
    proof=json.loads((HERE/'evidence'/'short.json').read_bytes())
    gen=roles()
    demand(len(gen)==len(proof)==113 and sum(x[-1]for x in gen)==796 and limit()==3592,'thin count')
    hist=Counter()
    total=0;deep=[]
    for j,((t,f,g,m),(i,G,mode,cert,c,n))in enumerate(zip(gen,proof)):
        demand(i==j and tuple(map(tuple,G))==t and n==m,'thin orbit')
        check_cert(t,mode,cert,True)
        p=len(cert);total+=p
        if mode=='forbidden':
            hist['forbidden']+=1;continue
        if low_bound(f,p,g)[0]>=0:
            hist['conflict']+=1;continue
        v=cube(t)
        demand(v==c,'repricing')
        deep.append((i,f,p,v))
        if lightweight(f,p,v)[0]>=0:
            hist['cube']+=1;continue
        demand(t==NORMAL and f==[13,13,39] and not p,'unexpected residual')
        terms=normal.verify(True)
        for x,y,z in TEMPLATES:
            need=target((x,y,z))
            a=terms['parent']+(50+y)*(50+z)+(40+y)*13+(40+z)*13+(46+x)*39
            demand(a>=min(need,modified((x,y,z))),'misallocated short axis')
        hist['parents']+=1
    demand(hist['forbidden']==hist['parents']==1,'wrong residual')
    return dict(orbits=len(proof),initial=796,disjoint=total-1,branches=hist,details=deep,
                normal=normal.verify(True))

def two_slots():
    # Each pair is a perfect matching with a constant aligned orientation.
    testing=[]
    for small in (False,True):
        domains=[SHORT if small else ALL,ALL,ALL]
        for x in product((6,9),repeat=3):
            if x.count(6)%2:continue
            fees=[]
            for m,(i,j,k)in zip(x,AX):
                costs={}
                for a,b in product(domains[i],domains[j]):
                    h=(m,)*4
                    costs[a,b]=cell(a>=4,b>=4,*forbidden(h,h,a,b)[:2])
                fees.append(costs)
            faces=[sum(u.values())for u in fees]
            core=sum(max(fees[t][p[i],p[j]]for t,(i,j,k)in enumerate(AX))for p in product(*domains))
            c=(51 if small else 50)*2500+core+40*(faces[0]+faces[1])+(46 if small else 40)*faces[2]
            demand(c==(134563 if small else 135806),'two slots',faces,core,c)
            testing.append((small,x,faces,core,c))
    return testing

def fixed_cuts():
    from profiles import conflict
    # Minimum on a five-role versus ten-role pair. Strong, with the
    # extra projection test at a saturated pair only.
    lo=min(sum(cell(a>=4,b>=4,*conflict((x,y,x,y),a,b)) for a,b in product(SHORT,ALL))
           for x,y in product(range(1,15),repeat=2))
    demand(lo==8,'five by ten')
    scores={}
    for w in (2,3):
        for count in (2,3):
            # X and Y restricted. Possibly Z also restricted.
            lower=(134330 if count==2 else 134239) if w==2 else (130874 if count==2 else 132060)
            pairs=([2578,2578,2595]if w==2 else [2558,2558,2595])if count==2 else [2595]*3
            singles=([51,51,50] if count==2 else [51]*3)
            margins=[]
            for h in product(range(0,7,2),repeat=3):
                a,b,c=h
                ext=sum(x*y for x,y in zip(pairs,h))+sum(x*y for x,y in zip(singles,(b*c,a*c,a*b)))+a*b*c
                margins.append((lower+ext-price(h,w),h))
            demand(min(margins)[0]>=0,'two or three restricted axes',w,count,min(margins))
            scores[str((w,count))]=min(margins)
    for refs in (0,1):
        lower=135806 if not refs else 134563
        gaps=[]
        for h in product(range(0,7,2),repeat=3):
            a,b,c=h
            u=lower+2578*sum(h)+50*(a*b+a*c+b*c)+a*b*c
            gaps.append((u-price(h,2),h))
        demand(min(gaps)[0]>=0,'two slots')
        scores['two_slots_'+str(refs)]=min(gaps)
    for h in product(range(0,7,2),repeat=3):
        for e in (16,78):
            demand(paircap(h,e)==min((52+x)*((50+y)*(50+z)+e)-base(h)for x,y,z in permutations(h)),'pair minimum')
        demand(modified(h)==min(3425+13*(y+z)+39*x+(50+y)*(50+z) for x,y,z in permutations(h)),'short minimum')
    return dict(five_by_ten_min=lo,margins=scores)
def summary():
    rows=[]
    for h in H:
        r=[price(h,w)for w in range(1,9)]
        demand(all(x>y for x,y in zip(r,r[1:])),'nondecreasing',h,r)
        b=base(h)
        rows.append(dict(h=h,prices=r,winner=best(h)[1],
                         third=[b+paircap(h,16),b+modified(h),b+balanced(h)]))
    demand(rows[0]['prices']==list(TRIPLE[1:]),'baseline')
    quantity=Counter(best(tuple(2*x.bit_count()for x in j))[1]for j in product(range(8),repeat=3))
    return dict(coordinates=rows,by_mask=quantity)
if __name__=='__main__':
    print(summary()['by_mask'])
    print(two_slots()[0],fixed_cuts())
    print(standard(HERE/'scratch'/'r146.txt'),flush=True)
    print(short())
