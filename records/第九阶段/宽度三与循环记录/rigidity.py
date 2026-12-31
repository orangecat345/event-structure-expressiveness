"""Finite facts for the equality classification at width three.
Reads only centre records and the exact input rules. No search solver.
"""
from itertools import product,combinations,permutations
from collections import Counter
from reference import HERE,demand
from corner import blocked,distinct,physical,FACES,SELECT,OTHER,route
from catalog import c,lab,lift_test,propagate
from shelter import centres,cut,private
from profiles import SIG
from anchors import LINKS
from observed import summary,lookup,base,price

def groups(half=False):
    rows=[set(physical(t,k)[1]for t in block for k in range(16))for block in FACES[:43]]
    if half:
        rows[29]={physical('2012',k)[1] for k in range(16)}
        rows[33]={physical('1220',k)[1] for k in range(16)}
        rows.append({physical('2112',k)[1] for k in range(16)})
    return rows
def canonical(rows):return set(map(frozenset,rows))
def isolate():
    domain=[(x,y)for x in range(8)for y in range(256)if not x&blocked(y)]
    B=[p for p in domain if 0 in p]
    demand(len(domain)==272 and len(B)==263,'domain')
    demand(all(distinct(p,(x,0))for x in range(8)for p in domain if p!=(x,0)),'registration isolate')
    checks=[]
    for j in range(8):
        h=2*j.bit_count()
        A={}
        for p in domain:
            x,y=p
            if x&j and y:A.setdefault((x,y.bit_count()),[]).append(p)
        demand(len(A)==h,'new points')
        for a,K in A.items():
            for p in K:
                for q in domain:
                    if q not in K:
                        demand((p[0]&j)!=(q[0]&j) or distinct(p,q),'unseparated layer')
        checks.append((j,h,sum(map(len,A.values()))))
    return dict(domain=len(domain),basis=len(B),empty_pending=8,extra=checks)
def axes():
    seen=[]
    for i,H in enumerate(c.records()):
        if len(H)!=43:continue
        v=propagate(H,3)
        if isinstance(v,str):continue
        a,b=v
        demand(a==b and canonical(a)==canonical(groups()),'unnormalized 50')
        seen.append(i)
    demand(seen==[545],'50 centre')
    data=[]
    for row in centres():
        i,A,B,w,O=row
        if i not in (541,556):continue
        a,b,x,y=(21,28,44,115)if i==541 else (19,35,140,211)
        D=private(row)
        demand(x in D[a] and y in D[b] and not c.agrees(x,y),'unprotected side')
        for k in range(4):
            _,ac=cut(*row,k)
            for j in (a,b):
                demand(j not in ac,'unexpected active choice')
                for r,q in ac.items():
                    line=q if r in (19,21,28,29)else A[r]
                    demand(any(not c.agrees(x,y)for x in A[j]for y in line),'parallel line')
        cases=0;without=0
        for F in lab.genall(A,B):
            if not lift_test(F):continue
            cases+=1
            if F[a]&F[b]:continue
            without+=1
            demand(i==556 and F==A and canonical(F)==canonical(groups(True)),'nonunique thin')
        data.append([i,a,b,cases,without])
    demand(data==[[541,21,28,39,0],[556,19,35,13,1]],'incomplete lifts')
    return dict(standard=seen,short=data)
def signs():
    demand(SIG[7,7,7]=={((0,0,1),(0,1,0),(1,0,0))},'rows')
    full=groups()
    routes=[]
    for g,d in ((31,1),(33,0)):
        reach=set()
        for k in range(16):
            for r in SELECT+OTHER:
                if r[0]!=g:continue
                e,side,p,q,_=route(r,k)
                demand(d==e^side and {physical(t,k)[1] for t in r[1:3]}<=full[g],'lift direction')
                reach.add(p[1])
        demand(reach=={x for pair in LINKS for x in pair},'nonuniform links')
        routes.append((g,d,sorted(reach)))
    # At the remaining fixed pair the actual projection uniquely identifies
    # one of the three rows and thus the sign of this axis.
    demand(all(len({(p[j],p[k])for p in next(iter(SIG[7,7,7]))})==3 for j,k in combinations(range(3),2)),'ambiguous label')
    return routes
def prices():
    rows=summary()['coordinates']
    gaps=[]
    for row in rows:
        h=row['h']
        a,b,c=sorted(row['third'])
        demand(a==row['prices'][2] and b>a,'tied branch')
        if row['winner']!='pair':demand(min(h)>0,'missing extra layer')
        gaps.append((b-a,h))
        for x,y,z in permutations(h):
            if row['winner']=='pair':
                demand((53+x)*(50+y)*(50+z)>a,'additional full face')
                demand((52+x)*16<(38+x)*16+7*(50+z-16),'other full axis')
            if row['winner']=='standard':demand((51+x)*(50+y)>(50+x)*(50+y)+39,'standard margin')
            if row['winner']=='restricted':
                demand((52+x)*(50+y)>(51+x)*(50+y)+13 and (51+y)*(50+z)>(50+y)*(50+z)+39,'thin margin')
    return dict(sizes=len(rows),smallest_gap=min(gaps))
def verify():
    return dict(isolates=isolate(),axes=axes(),anchors=signs(),gaps=prices())
if __name__=='__main__':print(verify())
