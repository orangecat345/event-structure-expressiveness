"""Independent finite checks for the rank, the integral DP and chart symmetries."""
from itertools import product,combinations,permutations,combinations_with_replacement
from collections import Counter
from copy import deepcopy
from math import prod
from fractions import Fraction
from pathlib import Path
import price,rank,independent,active
from price import need
import wreath

def triples():
    G=price.reduced(52,price.A)
    B=price.reduced(57,price.B)
    D=price.data();trials=0
    # All orders, without using the ordering key to optimize.
    for n in range(1,4):
        for k in range(n+1):
            lo=None
            for gs in combinations_with_replacement(G,n-k):
                for bs in combinations_with_replacement(B,k):
                    rows=gs+bs
                    v=max(price.count(p)[0]for p in permutations(rows))
                    need(v==price.count(sorted(rows,key=price.order))[0],'exchange')
                    need(v**n>=prod(price.repeated(x,n)for x in rows),'mixed geometric mean')
                    lo=v if lo is None else min(lo,v)
                    trials+=1
            need(lo==D[n-k,k],'pruned a cheaper option')
    for q in range(1,price.LIMIT+1):
        for n,H in [(0,G),(q,B)]:
            need(min(price.repeated(t,q)for t in H)==D[q-n,n],'homogeneous minimum')
    return dict(ordinary=G,rotated=B,multisets=trials,limit=price.LIMIT)

def circuit():
    total=[]
    for n in range(1,price.LIMIT+1):
        R=price.report(n)
        forced=[b for b,v in enumerate(R)if v['product_forced']]
        unresolved=[b for b,v in enumerate(R)if v['result']=='open']
        need(all(v['result']==('fits'if i==0 else 'exceeds') for i,v in enumerate(R))or n>16,'budget')
        if n<=12:
            bound=[0,1,2,3,4,3,3,3,3,2,2,2,-1][n]
            need(forced==[i for i in range(bound+1)if n-i<=10],'region')
        if n==17:need(unresolved==[1],'first missing threshold')
        total.append(dict(n=n,rigid=forced,unresolved=unresolved,ordinary=R[0],
            one=R[1],all=R[-1]))
    dual=[]
    for a,t in [(429,5),(432,6)]:
        r=independent.table(32,a)
        need(all(r[i]>(8*57)**i for i in range(1,t+1))and r[t+1]<(8*57)**(t+1),'independent crossing')
        dual.append(dict(multiplier=[a,8],tight=independent.estimate(t,a==432),
                         open=independent.estimate(t+1,a==432)))
    need(429**2*51**3>8**2*52**5 and 429>8*51,'density')
    return dict(rows=total,independent=dual)

def groups(n):
    B=wreath.Action(n);counts=Counter();order=0
    for U in B.subspaces:
        for K,gens in B.groups:
            if not K<=U.stab:continue
            for b in U.derivations(K,gens):
                G=[dict(perm=list(B.R[h][0]),sign=list(B.R[h][1]),shift=list(B.V[b[h]]))for h in gens]
                G.extend(dict(perm=list(range(n)),sign=[1]*n,shift=list(B.V[v]))for v in U.trans)
                C=rank.chain(n,G)
                rank.verify(n,G,C)
                need(C['rank']==U.rank and C['linear_order']==len(K),'group size')
                expected={B.V[t]for t in U.U}
                span={tuple(sum(x*y[i]for x,y in zip(z,C['rows']))%3 for i in range(n))
                      for z in product(range(3),repeat=C['rank'])}
                need(span==expected,'bad pivots')
                d=price.monodromy.solve(n,G)['bad']
                need(d>=C['rank'],'rank')
                counts[d,C['rank']]+=1
                order+=C['effective_order']
    total=sum(counts.values())
    need(total==[0,6,112,4164][n],'subgroup census')
    return dict(n=n,actions=total,orders=order,classes=[[*a,t]for a,t in sorted(counts.items())])

def chart_graph():
    # Independent mask expansion. A pair agrees on every common suffix iff
    # after deleting its common part, the two remaining masks have equal OR.
    V=list(product(range(3),repeat=4))
    def rot(m):return (m&192)|((m&3)<<4)|((m&60)>>2)
    def word(x,r):return sum(((k==2)*3 if k!=1 else 1+(r>>j&1))<<(2*j)for j,k in enumerate(x))
    def color(mask):
        v=0
        for i,c in enumerate([3,3,5,5,6,6,7,7]):
            if mask>>i&1:v|=c
        return v
    cand={(x,y)for x,y in product(V,repeat=2)if x[3]<y[3]and sum(a>b for a,b in zip(x,y))>=2}
    need(len(cand)==567,'edge size')
    seen=set();edges=set();actions=0;inall=set()
    for k in range(16):
        r=tuple(1+(k>>j&1)for j in range(4))
        for x,y in combinations(V,2):
            a,b=word(x,k),word(y,k)
            need((color(a&~b)==color(b&~a))==((x,y)in cand or(y,x)in cand),'incompatible chart pair')
        for x,y in sorted(cand):
            a,b=word(x,k),word(y,k)
            need(active.literal(x,y,r)==(a,b),'different chart')
            inall.add((a,b))
            if k in (0,1,3,7,8,9,11,15):
                for _ in range(3):
                    edges.add((a,b))
                    a,b=rot(a),rot(b)
            for i,(m,n)in enumerate(zip(x,y)):
                if not m or not n:continue
                shift=2*i
                other=(k>>i&1)^int(m==n==2)
                bit=1<<(other+shift)
                z=tuple(v-int(k0==i) for k0,v in enumerate(x))
                t=tuple(v-int(k0==i) for k0,v in enumerate(y))
                j=k if m==n else k^(1<<i)
                need((z,t)in cand and (a^bit,b^bit)==(word(z,j),word(t,j)),'transition')
                actions+=1
        seen.add(tuple(sorted([word(x,k)for x in V])))
    need(edges==inall and len(seen)==16,'rotations missed a chart')
    L={y for x,y in cand};H={x for x,y in cand}
    sets=[set(V)-L,{x for x in V if x[-1]==1 or x not in L|H},set(V)-H]
    need(set.union(*sets)==set(V)and all(len(s)==41 and
         all((x,y)not in cand for x,y in product(s,repeat=2))for s in sets),'tags')
    need(len(set.intersection(*sets))==14,'isolated')
    return dict(charts=len(seen),edges=len(edges),moves=actions,groups=[len(s)for s in sets])

def diagnostics():
    n=30
    G=rank.paired(n)
    R=rank.solve(G,True)
    P=deepcopy(R['translations']);del R['translations']['certificate']
    need(R['price']['result']=='exceeds'and price.bounds(n,n//2)['result']=='open','rank gain')
    tests=[]
    for i in range(4):
        x=deepcopy(P)
        if i==0:x['certificate'][0][1][0]=0
        if i==1:x['rows'][0][0]=0
        if i==2:x['certificate'].pop()
        if i==3:x['linear_order']=2
        try:rank.verify(n,G['generators'],x)
        except ValueError as err:tests.append(str(err))
    need(len(tests)==4,'corruption')
    return dict(action=R,refused=tests)
