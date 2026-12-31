"""Anchor assignments for 51-face centres."""
from large import *
from five import paths
from inherit import NAT
from itertools import combinations
from functools import lru_cache
from corner import FACES,physical
def centres():
    for i,A,B in survivors():
        if i not in lab.BIDS:continue
        w=witness(A)
        old=[set(c.OCC[h])for h in c.records()[i]]
        yield i,A,B,w,old
def cut(i,A,B,w,old,k):
    mapping=paths((0,)+w['perm'])
    S=[{c.named(x,k) for x in c.V if c.named(x,k)in g} for g in A]
    act={}
    for (j,r),(_,choices) in zip(w['roles'],mapping):
        u=[pair[:2] for pair in choices if set(pair[:2])<=S[j]]
        demand(len(u)==1,'choice',u,j,k)
        act[j]=u[0]
    return S,act
def findrep(S,act,omit=(),extra=True,pairwise=True):
    options={}
    passive=[i for i in range(len(S))if i not in act and i not in omit]
    for j in passive:
        required=list(act.values())+[S[b]for b in omit]
        options[j]=[x for x in sorted(S[j]) if all(x not in S[r]for r in range(len(S))if r!=j)
            and all(any(not c.agrees(x,y)for y in g)for g in required)]
        if not options[j]:return None
    def walk(d,z):
        if not d:return z
        j=min(d,key=lambda m:len(d[m]))
        for x in d[j]:
            if pairwise and any(c.agrees(x,y)for y in z.values()):continue
            q=walk({r:t for r,t in d.items()if r!=j},{**z,j:x})
            if q:return q
    return walk(options,{})

def private(row):
    i,A,B,w,O=row
    return [{x for x in h if sum(x in k for k in B)==1}for h in A]
def premium(row):
    i,A,B,w,O=row
    g=private(row)
    demand(all(g),'missing base point')
    L=[j for j,_ in w['roles']]
    P={L[n]for n in (1,2,4)}
    good=[j for j in range(44)if j not in P and
        all(v==j or all(any(not c.agrees(x,y)for x in g[j])for y in g[v])for v in range(44))]
    demand(len(good)+7>=41,'passive loss',i)
    isolated=[j for j,h in enumerate(A) if all(v==j or any(not c.agrees(x,y)for x in h for y in r)
              for v,r in enumerate(A))]
    demand(len(isolated)+7>=48 and set(L)<=set(isolated),'individual charges')
    r=paths((0,)+w['perm'])
    allp=[s for _,s in r]
    for j,(e,opts) in zip(L,r):
        demand(len(opts)==8,'path count')
        for t in opts:
            demand(set(t[:2])<=A[j] and t[1]in g[j] and (not e or t[0]in g[j]),'lost point')
    for a,b in combinations(range(5),2):
        demand(all(any(not c.agrees(x,y)for x in u[:2]for y in v[:2])
            for u in allp[a]for v in allp[b] if u[2]==v[2]),'route pair contact',i,a,b)
    for e,t in ((1,0),(2,0),(4,3)):
        demand(all(any(z[:2]==v[2:]for z in allp[t])for v in allp[e]),'broken image')
    # Terminals actually used in R_H can be taken as the images of one precursor.
    demand({(x,y)for p in (1,2)for _,_,x,y in allp[p]}=={t[:2]for t in allp[0]}
           and {t[2:]for t in allp[4]}=={t[:2]for t in allp[3]},'terminal identities')
    if i!=544:
        demand(all(all(any(not c.agrees(x,y)for y in g0)for x in v[:2]for k,g0 in enumerate(A)if k!=L[-1])
                   for v in allp[-1]),'unprotected X',i)
    else:
        more=[19,20,23,29,33]
        demand(not set(more)&set(L) and set(more)<=set(isolated),'second fork')
        pp=paths((0,1,3,2))
        for j,(_,Z) in zip(more,pp):demand(all(set(t[:2])<=A[j] for t in Z),'other endpoint')
        demand(all(not c.agrees(v[3],u[3])for x in (0,1,2)for y in (3,4)
                   for v in pp[x][1]for u in pp[y][1]if v[2]==u[2]),'second centre')
    return dict(index=i,isolated=len(isolated)+7,safe=len(good)+7,roles=L,extra_pair=i!=544)
def certify():
    return [premium(row)for row in centres()]
def mixed(row,k):
    i,A,B,w,old=row
    g=private(row)
    S,ac=cut(*row,k)
    use=[h&g[j] if h&g[j]else old[j]&g[j]for j,h in enumerate(S)]
    picked=findrep(use,{j:A[j]for j in ac},pairwise=False)
    demand(picked,'no anchors',i,k)
    p={j:[u] for j,u in picked.items()}
    p.update({j:v[1:]if j in (19,21,28,29)else v for j,v in ac.items()})
    fixed=[(j,x)for j,h in p.items()for x in h]
    for slot in (0,3):
        t=w['roles'][slot][0]
        demand(t in (19,21,28,29) and all(j==t or any(not c.agrees(x,y)for y in ac[t]) for j,x in fixed),'terminal pair not protected')
    demand(all(x in g[j]for j,x in fixed),'not private')
    demand(all(any(not c.agrees(x,z)for z in b)for j,x in fixed for a,b in enumerate(A)if a in ac and a!=j),'unsafe')
    demand(all(any(not c.agrees(x,y)for x in l for y in r)for l,r in combinations(ac.values(),2)),'whole')
    odds=[j for j,x in picked.items()if all(not c.agrees(x,y) for q,F in list(ac.items())+list(p.items()) if q!=j for y in F)]
    four=[q for q in combinations(fixed,4)if all(c.agrees(x[1],y[1])for x,y in combinations(q,2))]
    dup=[q for q in combinations(fixed,3) if len({a for a,x in q})==2 and all(c.agrees(x[1],y[1])for x,y in combinations(q,2))]
    return dict(dup=dup,i=i,k=k,singletons=7+len(odds),cliques=len(four),example=four[:2],
                moved=sorted(j for j,x in picked.items()if x not in S[j]))
def ten(row):
    i,A,B,w,O=row
    demand(i in (439,481,544),'not a ten role centre')
    drop={439:None,481:26,544:35}[i]
    for k in range(16):
        demand(not codes(B,k),'extra anchor bridge')
        for j in range(43):
            if j==drop:continue
            L={physical(v,k)[1] for v in SKELETON[j]}
            demand(any(L<=h for h in A),'missing role',i,j,k)
    return dict(index=i,ignored_ordinary_line=drop)
def geometry():
    results=[];more=[]
    for row in centres():
        if row[0]in (541,556):
            freq=[Counter()for i in range(5)]
            samples=[]
            for k in range(4):
                rec=mixed(row,k)
                demand(not rec['cliques'] and rec['singletons']>=21,'diagonal budget')
                del rec['dup'],rec['example']
                more.append(rec)
                _,ac=cut(*row,k)
                sample=[]
                for j,((b,_),(_,pairs)) in enumerate(zip(row[3]['roles'],paths((0,)+row[3]['perm']))):
                    hit=[t for t in pairs if t[:2]==ac[b]]
                    demand(len(hit)==1,'ambiguous route')
                    sample.append(hit[0])
                    freq[j][hit[0][2]]+=1
                samples.append(sample)
            for r in samples:
                for t,p in ((0,2),(3,4)):
                    demand(any(u[t][:2]==r[p][2:] for u in samples),'misaligned predecessor')
            demand(all(r[0][2]==r[3][2]for r in samples),'different terminal identities')
            demand(all(x==freq[0] and len(x)==4 for x in freq),'biased short source')
        else:results.append(ten(row))
    return dict(ten=results,five=more)

if __name__=="__main__":
    print(certify()); print(geometry())
