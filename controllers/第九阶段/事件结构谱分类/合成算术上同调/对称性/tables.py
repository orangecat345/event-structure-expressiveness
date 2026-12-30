"""Canonical visible supports force the action table on the eight names."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from functools import lru_cache
from pathlib import Path
import sys,json
from catalog import groups,order
from basis import need,bits
from returns import counted
from lower import chart
from starproof import named
import extensions as X
C=X.C
P=tuple((0,)+p for p in permutations(range(1,4)))
ROT=(0,2,3,1)
def push(x,p):
    y=[0]*4
    for i,t in enumerate(x):y[p[i]]=t
    return tuple(y)
def flipmask(x,p):return sum(1<<(3-p[i])for i in range(1,4)if x&(1<<(3-i)))
def colors(g,p):
    return {i:g.index(tuple(push(x,p)for x in t))for i,t in enumerate(g)}
def same(a,b):return order.U[a&~b]==order.U[b&~a]
def fill(n):
    """Lower and upper bounds for the support relation. No symmetry assumed
    after the canonical centre is known.
    """
    G=groups(n)
    def fold(x):return tuple(((x>>i)&3).bit_count()for i in (0,2,4,6))
    V={named(x,0)for x in order.V}
    A=[{named(x,0)for x in g}for g in G]     # all mandatory memberships
    D={x:{i for i,g in enumerate(A)if x in g or x not in V and all(same(y,x)for y in g)}
       for x in range(256)}                   # possible memberships
    exp={x:{i for i,g in enumerate(G) if fold(x) in g}for x in D}
    def feasible():
        return {(i,k):set.intersection(*(D[x^k]for x in g if x&k)) if any(x&k for x in g)
                else set(range(n)) for i,g in enumerate(A)for k in bits(255)}
    record=[]
    while True:
        need(all(d and exp[x]<=d for x,d in D.items()),'lost the explicit table')
        need(all(i in exp[x]for i,g in enumerate(A)for x in g),'false compulsory pair')
        sizes=sum(map(len,A)),sum(map(len,D.values()))
        if record and record[-1]==sizes:break
        record.append(sizes)
        for i in range(n):A[i].update(x for x,d in D.items()if d=={i})
        N=feasible()
        for (i,k),t in N.items():
            need(t,'no possible target')
            if len(t)==1:A[next(iter(t))].update([x^k for x in A[i]if x&k])
        D={x:{i for i in d if all(N[i,k]&D[x^k]for k in bits(x))
              and all(same(x,y)for y in A[i])}for x,d in D.items()}
        if n==50:
            for x in D:
                for k in bits(255^x):D[x]&=set.union(*(N[i,k]for i in D[x|k]))
    need(D==exp and all(i in d and x in A[i]for x,d in D.items()for i in d),'support not forced')
    N=feasible()
    need(all(len(N[i,k])==1 for i,g in enumerate(A)for x in g for k in bits(x)),'unresolved action')
    return record

def equiv(G,A,p):
    a=colors(G,p)
    a[None]=None
    need(a[A['start']]==A['start'],'start moved')
    for i,h in enumerate(A['table']):
        k=A['table'][a[i]]
        need(flipmask(h['blocked'],p)==k['blocked'],'wrong permutation of output')
        for j,t in enumerate(h['next']):
            need(a[t]==k['next'][p[j]],'action not equivariant')

def install(G,A,choice):
    shift=len(G)-1
    names,tab,_=C.structure(C.FULL)
    R=[dict(out=[7^t['blocked'],0,0,0],next=[None]*12) for t in A['table']]
    R.extend(dict(out=[7^x,int(x==7),0,0],next=[None]*12)for x in range(1,8))
    def label(i,b):return 4+2*((i-1)%4)+b
    def put(s,b,k):
        need(R[s]['next'][b] in (None,k),'inconsistent extension')
        R[s]['next'][b]=k
    for s,t in enumerate(A['table']):
        for i,k in enumerate(t['next']):
            if k is not None:
                for b in (0,1):put(s,label(i,b),k)
    states={x:k for k,t in enumerate(G)for x in t if len(t)==1}
    empty=states[(0,)*4]
    for x in range(8):
        for i in range(3):
            if not x>>i&1:put(shift+x if x else empty,i,shift+(x|1<<i))
    put(shift+7,3,A['start'])
    for i,(u,b,p,q) in enumerate(choice,1):
        a=3-i;done=shift+(1<<a)
        for m,k in ((1,u),(2,b)):
            s=states[tuple(m if j==i else 0 for j in range(4))]
            put(s,a,k)
        put(u,label(i,0),done);put(u,label(i,1),done)
        put(b,label(i,0),p);put(b,label(i,1),q)
        put(p,label(i,1),done);put(q,label(i,0),done)
    return dict(actions=names,start=empty,table=R)


def validate(f,n):
    names,g,_=C.structure(C.FULL)
    need(f['actions']==names,'alphabet')
    queue=[((0,0),f['start'])]
    R=defaultdict(set);R[0,0].add(f['start'])
    used=defaultdict(set);edges=0
    for x,s in queue:
        row=f['table'][s]
        t,b,T=g[x]
        need(row['out']==[t,int(b),0,0],'bad output')
        for a,y in T.items():
            z=row['next'][a]
            need(type(z)is int,'not closed')
            used[s].add(a)
            edges+=1
            if z not in R[y]:R[y].add(z);queue.append((y,z))
    need(len(R)==272 and len(used)==len(f['table'])==n+7,'not reachable')
    for s,row in enumerate(f['table']):
        need(used[s]=={i for i,v in enumerate(row['next'])if v is not None},'extra edge')
    need(max(map(len,R.values()))==(2 if n in (43,47)else 1),'width')
    return dict(pairs=len(queue),edges=edges,split=len(queue)-len(R))

def fullsym(g,f,p):
    idx=colors(g,p)
    n=len(g)
    idx.update({n-1+i:n-1+flipmask(i,p)for i in range(1,8)})
    idx[None]=None
    def letter(a):
        if a<3:return 3-p[3-a]
        if a==3:return a
        t,s=divmod(a-4,2)
        return 4+2*((p[(t+1)%4]-1)%4)+s
    need(idx[f['start']]==f['start'],'reset')
    for i,row in enumerate(f['table']):
        z=f['table'][idx[i]]
        if z['out']!=[flipmask(row['out'][0],p),*row['out'][1:]]:return False
        for j,v in enumerate(row['next']):
            if idx[v]!=z['next'][letter(j)]:return False
            if j>=4 and row['next'][j^1]!=v:return False
    return True

def cycle(G,A,sub):
    n=len(G)
    D=[X.choices(A['table'],i)for i in range(1,4)]
    opts=[{(u,b,p,q)for u,b,p,q in d['choices']if u==p==q}for d in D]
    def natural(i):
        def look(t):return G.index((tuple(t if z==i else 2 for z in range(4)),))
        return look(0),look(1),look(0),look(0)
    ref=tuple(natural(i)for i in range(1,4))
    need(all(a in g for a,g in zip(ref,opts)),'not a legal extension')
    f=install(G,A,ref)
    result=validate(f,n)
    need(all(fullsym(G,f,p)for p in sub),'not symmetric')
    if n in (47,50):
        # For 47 no extra alternatives at all. For 50 erasure requires u=p=q.
        need(n==50 or all(len(t['choices'])==1 for t in D),'extra split')
        rot=colors(G,ROT)
        def move(t):return tuple(rot[i]for i in t)
        R=[]
        for a in sorted(opts[0]):
            t=a,move(a),move(move(a))
            need(move(t[-1])==a and all(x in o for x,o in zip(t,opts)),'C3')
            q=install(G,A,t)
            need(fullsym(G,q,ROT)and validate(q,n)==result,'bad extension')
            R.append(dict(choices=t,reflections=all(fullsym(G,q,p)for p in P)))
        need((len(R),sum(u['reflections']for u in R))==((1,1)if n==47 else (16,4)),'classification')
        result.update(extensions=R)
    return result

def audit():
    report={}
    for n in (43,45,47,50):
        G=groups(n)
        A=counted(order.H,(2,)*4,G)
        need(A['states']==n,'size')
        V=order.check_named(A)
        sub=[p for p in P if all(tuple(push(x,p)for x in g)in G for g in G)]
        need(len(sub)==(2 if n<47 else 6),'point group')
        for p in sub:equiv(G,A,p)
        report[n]=dict(supports=len(G),group=sub,split=len(V['split']),cycle=cycle(G,A,sub),
                       closure=fill(n)if n in (47,50)else [])
    return report
if __name__=='__main__':print(json.dumps(audit(),indent=2))
