"""Observed instances use only existing anonymous past masks and a reference
summary. Synthetic instances use the independent place and support routines.
"""
from collections import Counter
from pathlib import Path
import json,sys,hashlib
from itertools import combinations_with_replacement as multisets
from random import Random
import basis,rankcounts,forest,condition
from basis import need,bits,masks,price,Plan
BASE=Path(__file__).resolve().parent
WM=BASE.parents[1]/'WaitMerge无模板推导'
sys.path.insert(1,str(WM))
import distances,blind,taps

def observed():
    src=WM/'out'
    ref=json.loads((src/'observed.json').read_text(encoding='utf8'))['details']
    report={}
    for f in sorted(src.glob('observed-*.poset.json')):
        a=json.loads(f.read_text(encoding='utf8'))
        name=f.name[len('observed-'):-len('.poset.json')]
        U=(1<<len(a))-1
        rest=U;levels=[]
        while rest:
            w=sum(i for i in bits(rest) if not a[i.bit_length()-1]&rest)
            need(w,'not a poset')
            need(all(a[i.bit_length()-1]==U^rest for i in bits(w)),'not a layered order')
            levels.append(w)
            rest^=w
        sizes=list(map(int.bit_count,levels));n=sizes[0]
        if sizes!=[n,1,1,n]:
            report[name]=dict(layers=sizes,scope='rejected layers')
            continue
        # Enumerate ideals by extension, never words. Count each cut exactly once.
        buf=[0];seen={0};full=levels[0]|levels[1]
        y=[0]*(1<<n)
        for W in buf:
            if W&full==full:y[condition.pack(W,levels[-1])]+=1
            for i in bits(U^W):
                if a[i.bit_length()-1]&~W:continue
                if W|i in seen:continue
                seen.add(W|i);buf.append(W|i)
        obs=forest.counts(y)
        result=forest.recover({k:v for k,v in obs.items() if k!='empty'})
        need(result['late']==[(1<<n)-1] and result['price']['external']==ref[name]['external'],
             'independent price comparison failed')
        report[name]=dict(layers=sizes,ideals=len(seen),scope='cut',obs=obs,recovered=result)
    need(len(report)==9 and sum('obs'in x for x in report.values())==8,'missing observations')
    return report

def reference(n,L):
    # T_i = 0..n-1, F=n, real return j has column n+1+j
    m=len(L)
    E=[(i,n,0) for i in range(n)]+[(n,n+1+j,0)for j in range(m)]
    for j,x in enumerate(L):
        if not x:E.append((n+1+j,n,1))
        for i in range(n):
            if x>>i&1:E.append((n+1+j,i,1))
    E.extend((n,i,1)for i in range(n)if not any(x>>i&1 for x in L))
    g=distances.materialize(n+m+1,E)
    # Walk to the publication, then allow arbitrary moves up to but excluding F'.
    u=0
    for i in range(n+1):
        u=g[u][i]
        need(u>=0,'first round failed')
    visited={0:u};todo=[0];y=[0]*(1<<n)
    for a in todo:
        u=visited[a]
        y[a&((1<<n)-1)]+=1
        for i,v in enumerate(g[u]):
            if v<0 or i==n:continue
            need(not (a>>i&1),'repeated event within cut')
            x=a|1<<i
            if x not in visited:todo.append(x);visited[x]=v
            need(visited[x]==v,'history dependence')
    need(y==rankcounts.weights(n,L),'configuration census')
    sol=blind.synthesize(g)
    need('collision'not in sol and sol['cost']==price(n,L)['external'],'blind support cost')
    need(distances.read_signs(sol)==sorted(E),'support signs')
    return len(g),sum(y),sol['cost']

def cross():
    tested=states=cuts=0
    for n,top in [(1,3),(2,3),(3,3)]:
        for m in range(1,top+1):
            for L in multisets(range(1<<n),m):
                a,b,_=reference(n,L)
                tested+=1;states+=a;cuts+=b
    return dict(tested=tested,states=states,cuts=cuts)

def benchmarks():
    R=Random(271823);ans=[]
    for n,m in [(16,13),(32,15),(48,23),(64,32),(96,63)]:
        L=[R.randrange(1,1<<n) for _ in range(m)]
        a=basis.sample(n,L,1,n)
        b=taps.recover(n,m,1,n,lambda s:n-s.bit_count()+sum(not s&r for r in L))
        need(a['late']==b['late'],'old decoder disagrees')
        ans.append(dict(n=n,m=m,minimum=a['minimum'],old=[b['peak'],b['used']],
                    new=[a['peak'],a['used']],distinct=a['distinct']))
    return ans

import rankcounts as r
from itertools import combinations_with_replacement as tuples
def small(N=4):
    seen={}
    nr=0
    for n in range(1,N+1):
      for m in range(1,6 if n<4 else 5):
       for rows in tuples(range(1<<n),m):
        w=r.measure(n,rows,n//2)
        need=r.need
        need(w==r.by_unions(n,rows,n//2),'unions')
        need(r.one_price(n,w if n>1 else r.measure(n,rows,1))==r.price(n,rows),'degrees')
        for a,b in {(0,n),(min(map(int.bit_count,rows)),max(map(int.bit_count,rows)))}:
          k=r.width(n,m,a,b)
          t=r.census_decode(n,{s:f for s,f in w.items() if s.bit_count()<=k},a,b)
          need(tuple(t['late'])==rows,'inverse')
          basis.sample(n,rows,a,b,list(reversed(range(n))))
          key=t['route'];seen[key]=seen.get(key,0)+1
          if not r.price_width(n,m,a,b):
            need(r.price_only(n,w[0],a,b)==t['price']['external'],'zero price')
            nr+=1
    return seen,nr
def pairs():
    ans=price=0
    for n in range(1,9):
     for high in range(n+1):
      for low in range(high+1):
       for m in [1,2,3,4,5,6,7,8,9,12,16]:
        k=r.width(n,m,low,high)
        for w,d in ((k,False),(r.price_width(n,m,low,high),True)):
         if not w:continue
         x,y=(r.price_pair if d else r.collision)(n,m,low,high)
         r.need(len(x)==len(y)==m and sorted(x)!=sorted(y) and
              all(low<=t.bit_count()<=high and t<1<<n for t in x+y),'invalid witness')
         f,g=r.measure(n,x,w),r.measure(n,y,w)
         r.need(f!=g and all(f[j]==g[j]for j in f if j.bit_count()<w),'separation')
         if d:
            r.need(r.price(n,x)['external']!=r.price(n,y)['external'],'same cost')
            price+=1
         else:ans+=1
    return ans,price

def plan_test():
    import itertools
    tested=0
    rng=Random(914)
    for n in range(1,5):
        for p in range(1,1<<(1<<n)):
            points={x for x in range(1<<n) if p>>x&1}
            f=Plan(points)
            need(len(set(f.B))==len(points),'cardinality')
            for s in f.B:
                need({x&s for x in points}==set(basis.powers(s)),'not shattered')
            y={s:rng.randrange(-200000,200000)for s in f.B}
            g=f.invert(y)
            need(set(g)==points and all(type(v)is int for v in g.values()) and
              all(y[t]==sum(v for x,v in g.items()if not t&x) for t in f.B),'integral solve')
            tested+=1
    return tested

def isolated():
    tested=0
    for n in range(1,9):
        U=(1<<n)-1
        for s in range(1,U+1):
            A=[[],[]]
            for x in basis.powers(s):A[x.bit_count()&1].append(U^x)
            need([t for t in range(U+1)if
               sum(not c&t for c in A[0])!=sum(not c&t for c in A[1])]==[s],'isolation')
            tested+=1
    return tested

def structures():
    detail=Counter()
    examples=[]
    def check(n,L):
        y=r.weights(n,L)
        obs=forest.counts(y)
        b=forest.collapsed_forest(n,L)
        ans=[]
        for omit in ('empty','full'):
            x=forest.recover({i:j for i,j in obs.items() if i!=omit},check=(omit=='empty'))
            need(b==x['forest'] and (not b or x['late']==sorted(L)),'forest recognition')
            ans.append(x)
        need(ans[0]==ans[1],'endpoint dependence')
        detail['forest'if b else 'other']+=1
        if b:
            need(obs==forest.simulate(n,L),'tree elimination')
        if not b or n<=2:
            if n==1:K=0
            else:K=1<<(len(L)%n)
            v=condition.solve(n,len(L),K,condition.from_weights(n,K,y))
            p=forest.collapsed_forest(n,[x&~K for x in L])
            need(v['forest']==p and (not p or v['late']==sorted(L)),'conditioned inverse')
            detail['projected'if p else 'rejected']+=1
    for n in range(1,5):
        for m in range(1,6 if n<4 else 5):
            for L in multisets(range(1<<n),m):check(n,L)
    rng=Random(1814)
    for n in range(5,11):
        for _ in range(24):
            L=[rng.randrange(1<<n) for t in range(1+rng.randrange(8))]
            check(n,L)
            # Random forests built by attaching new vertices to an existing one.
            i=0;L=[0]*rng.randrange(3)
            while i<n:
                q=rng.randrange(1,min(4,n-i)+1)
                b=(1<<rng.randrange(i)) if i and rng.randrange(3) else 0
                L.extend([b|(((1<<q)-1)<<i)]*(1+rng.randrange(3)))
                i+=q
            L.extend(1<<rng.randrange(n) for _ in range(rng.randrange(5)))
            if L:check(n,L)
    for n,L in [(3,[3,5,6]),(3,[3,3,7]),(4,[7,3,6,5,12]),
        (6,[7,28,48,7,8,8,1,0]),(7,[15,17,33,65,3,6,12,9,0,1,3]),
        (8,[255]),(10,[1023,1022,510,480,3,127,0,8])]:
        y=r.weights(n,L)
        O=forest.counts(y)
        z=condition.demo(n,L,n-1)
        need(z['late']==sorted(L),'cut search failure')
        for K in masks(n,z['deleted']-1):
            need(not forest.collapsed_forest(n,[x&~K for x in L]),'nonminimal cut')
        examples.append(dict(n=n,L=L,ordinary=r.from_counts(y,0)[0],obs=O,
            first=forest.recover(O,details=True),solution=z))
    # These are two indistinguishable higher-order laws even with all pairs.
    A,B=r.collision(6,4,3,3)
    X,Y=[forest.counts(r.weights(6,T)) for T in [A,B]]
    need(X==Y and not forest.recover(X)['forest'],'pair counterexample')
    # Rank 2 is needed uniformly, even for a forest.
    J,K=[forest.counts(r.weights(4,T)) for T in [[3,12],[5,10]]]
    need(J['pairs']!=K['pairs']and all(J[k]==K[k]for k in J if k!='pairs'),'pair necessity')
    # No state space of size 2^n is built for this instance.
    n=40
    L=[0]*4+[3<<i for i in range(n-1)]*2+[1<<i for i in range(0,n,4)]
    O=forest.simulate(n,L);z=forest.recover(O)
    need(z['late']==sorted(L),'large forest failed')
    return dict(cases=dict(detail),examples=examples,large=dict(n=n,total=O['total'],
                m=len(L),external=z['price']['external']),pairs_fail=dict(left=A,right=B,obs=X))
