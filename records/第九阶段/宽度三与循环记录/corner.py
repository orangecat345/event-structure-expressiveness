"""Two named copies, W<=3. Independent corner and incidence certificate.
The 50-face classification and the return multiplier are prior theorems.
Run python -B corner.py [--full] in this directory. Standard library only.
"""
from collections import Counter, defaultdict
from itertools import product, combinations
from pathlib import Path
import json,sys
from reference import demand

# d,a,b,c order. The first bit of each pair names return 0. Seven extra
# isolated rows represent a nonempty registration set with no pending return.
G = """0000 0001 0002 0010 0011/1000 0012/1001 0020 0021/1010
0022/1011/2000 0100 0101/1020 0102/1021/2010 0110/1002 0111/1100
0112/1101/2020 0120/1012/2001 0121/1110/2002 0122/1111/2100 0200
0201/1120 0202/1121/2110 0210/1102 0211/1200 0212/1201/2120 0220/1112/2101
0221/1210/2102 0222/1211/2200 1022/2011 1102/2021 1120/2012 1122/2111
1202/2121 1212/2201 1220/2112 1221/2210 1222/2211 2022 2122 2202
2212 2220 2221 2222""".split() + ['T'+str(i) for i in range(1,8)]
FACES=[f.split('/') for f in G]
FORK=['1102','1120']
SIDE=[['0210','2021'],['0201','2012']]
# id, source sent to central fork (0), partner source (1), return types.
SELECT=[
 (21,'1102','0210',''), (24,'1112','0220','b'), (25,'2102','1210','d'),
 (28,'1102','2021',''), (31,'1202','2121','a'),
 (19,'1120','0201',''), (20,'1121','0202','c'), (23,'2120','1201','d'),
 (29,'1120','2012',''), (33,'1220','2112','a')]
OTHER=[(31,'2121','1202','dc'),(33,'2112','1220','db')]
ACTIVE={a for a,*_ in SELECT}
PRE={a for a,_,_,w in SELECT if w}
TER=ACTIVE-PRE
TYPES=(7,3,5,6)
def physical(row,k):
    if row[0]=='T': return int(row[1]),0
    v=sum((0 if a=='0' else 3 if a=='2' else 1<<(k>>i&1))<<(2*i)
          for i,a in enumerate(row))
    return 0,v
def blocked(y):
    z=0
    for i,m in enumerate(TYPES):
        if y>>(2*i)&3: z|=m
    return z
def out(p):
    x,y=p
    return (7^(x|blocked(y)),x==7)
def step(p,a):
    x,y=p
    if a<8: return (x,y^(1<<a)) if y>>a&1 else None
    if a<11:
        j=1<<(a-8)
        return (x|j,y) if out(p)[0]&j else None
    return (0,255) if x==7 else None
def execute(p,w):
    for a in w:
        p=step(p,a)
        demand(p is not None,'illegal word',a,w)
    return p
def distinct(p,r):
    # A witnessed separation, no completeness of this small test is needed.
    joint=p[1]&r[1]
    w=[i for i in range(8) if joint>>i&1]
    p,r=execute(p,w),execute(r,w)
    if out(p)!=out(r): return True
    # If a registration and a pending return hide each other, complete
    # only common legal suffixes. This routine is also used on special cuts.
    seen={(p,r)}
    todo=list(seen)
    for x,y in todo:
        if out(x)!=out(y):return True
        for a in range(12):
            u,v=step(x,a),step(y,a)
            if u is not None and v is not None and (u,v) not in seen:
                todo.append((u,v));seen.add((u,v))
    return False

def route(row,k):
    g,p,r,types=row
    demand({p,r}<=set(FACES[g]),'sources',row)
    tag=k;w=[];t=list(map(int,p));z=list(map(int,r))
    for s in types:
        i='dabc'.index(s)
        w.append(2*i+(tag>>i&1))
        t[i]-=1;z[i]-=1;tag^=1<<i
    a=''.join(map(str,t));b=''.join(map(str,z))
    kind=FORK.index(a);sign=SIDE[kind].index(b)
    u=execute(physical(p,k),w);v=execute(physical(r,k),w)
    demand(u==physical(a,tag) and v==physical(b,tag),'unexpected named endpoint')
    return kind,sign,u,v,w

def facts():
    universe={(x,y) for x in range(8) for y in range(256) if not x&blocked(y)}
    demand(len(universe)==272,'domain')
    for rev in (False,True):
        nxt=defaultdict(set)
        for p in universe:
            for i in range(12):
                z=step(p,i)
                if z is not None:
                    demand(z in universe,'invalid move')
                    a,b=(z,p) if rev else (p,z)
                    nxt[a].add(b)
        todo=[(0,0)];s=set(todo)
        for a in todo:
            for b in nxt[a]-s:todo.append(b);s.add(b)
        demand(s==universe,'not strongly connected')
    rows=Counter(q for h in FACES for q in h)
    demand(len(rows)==88 and sorted(x for x in rows if rows[x]>1)==FORK,'shape')
    demand(len(G)==50 and len(ACTIVE)==10 and len(TER)==4,'totals')
    for i,p,r,w in SELECT:
        for t in ([r,p] if w else [r]):
            demand(rows[t]==1,'representative not exclusive',t)
    facepairs=pointpairs=0
    for k in range(16):
        L=[[physical(t,k)for t in h] for h in FACES]
        for a in set(range(len(G)))-ACTIVE:
            for b in set(range(len(G)))-{a}:
                for x in L[b]:
                    demand(any(distinct(x,t) for t in L[a]),'ordinary face can be extended',a,b)
        for h,j in combinations(L,2):
            demand(any(distinct(p,r) for p in h for r in j),'faces touch',h,j)
            facepairs+=1
        for i,p,r,w in SELECT:
            for t in ([r,p] if w else [r]):
                for j in set(range(len(G)))-{i}:
                    demand(any(distinct(physical(t,k),z)for z in L[j]),'other face fits',i,t,j)
                    pointpairs+=1
    endpoints=defaultdict(lambda:[set(),set()])
    visits=defaultdict(Counter)
    summary=[]
    for row in SELECT+OTHER:
        hist=Counter()
        for k in range(16):
            kind,sign,u,v,w=route(row,k)
            hist[u]+=1;endpoints[u][sign].add(v)
        demand(len(hist)==4 and set(hist.values())=={4},'biased chart',row,hist)
        if row in SELECT:
            visits[kind,sign][int(bool(w))]+=1
        summary.append([row[0],row[1],row[2],row[3],kind,sign,sorted(v[1]for v in hist)])
    tests=0
    for low,high in endpoints.values():
        demand(low and high,'no partner')
        for l,h in product(low,high):
            demand(distinct(l,h),'compatible opposite witnesses')
            tests+=1
    demand(len(endpoints)==8,'eight named forks')
    for t,s in product(range(2),repeat=2):
        demand(visits[t,s]=={0:1,1:2-s},'routes',t,s)
    return dict(physical=272,chart_rows=len(rows),modes_faces=len(G),face_separations=facepairs,
                representative_separations=pointpairs,named_opposites=tests,routes=summary)

def conflict_table():
    # A four-corner subset is a bit mask; 00,01,10,11 have bits 1,2,4,8.
    # Under a missing direction pair a code touching 00 cannot have a
    # 1 anywhere on both axes. In fact only 00+10+01 need be excluded for
    # part of the charge, but 00+11 matters for the cross matches.
    allowed=[s for s in range(1,16) if not (s&1 and s&12 and s&10)]
    bills=[]
    for p,q in product((0,1),repeat=2):
        req=[10,12]+[5]*q+[3]*p
        # H x {1} and {1} x K always required, also column/row 0 for the
        # corresponding predecessor. Search all families, not only rectangles.
        best=next(t for t in range(1,5) if any(
            all(any(m&u==u for m in fam) for u in req)
            for fam in combinations(allowed,t)))
        demand(best==1+p+q,'local optimum',p,q)
        bills.append([p,q,best])
    cost=[[sum(i+j for i,j in product([0]+[1]*(2-s),[0]+[1]*(2-t)))
           for t in range(2)] for s in range(2)]
    demand(cost==[[12,7],[7,4]],'cost matrix')
    # Any three codes at a named double fork represent at most three pairs.
    pairs=list(product(range(2),repeat=2))
    minfee=min(sum(cost[s][t] for s,t in pairs if (s,t) not in cells)
               for cells in product(pairs+[None],repeat=3))
    demand(minfee==4,'missing pair bill')
    return dict(allowed_masks=allowed,bills=bills,penalties=cost,
                base=2500,extra=4*minfee,lower=min(51*50,2500+4*minfee))
def audit(full=False):
    result=dict(local=facts(),count=conflict_table())
    # Each missing allocation is transported to the origin through independent
    # chart permutations. Compute all weights instead of sampling a chart.
    weights=Counter()
    rows=[[route(r,k)[:3] for r in SELECT] for k in range(16)]
    for k,j in product(range(16),repeat=2):
        for i,(x,s,u) in enumerate(rows[k]):
            for h,(y,t,v) in enumerate(rows[j]):
                val=int(bool(SELECT[i][-1]))+int(bool(SELECT[h][-1]))
                weights[u,v,s,t]+=val
    demand(all(w==16*result['count']['penalties'][s][t] for (u,v,s,t),w in weights.items()),'average')
    demand(len(weights)==256,'weights')
    result['averaged_extra']=sum(min(weights[u,v,s,t] for s,t in product(range(2),repeat=2))
                                  for u,v in {(a,b) for a,b,_,_ in weights})//256
    demand(result['averaged_extra']==16,'named sum')
    if full:
        import faces
        co=faces.check()
        demand(co['cover'][0]==G[:43],'wrong standard mode')
        result['classification']=co['alternatives']
        import pair
        a=pair.build(2,True)
        demand(a['states']==2516 and a['named']['width']==3,'upper')
        result['upper']=a
    return result
if __name__=='__main__':
    print(json.dumps(audit('--full' in sys.argv),indent=2))
