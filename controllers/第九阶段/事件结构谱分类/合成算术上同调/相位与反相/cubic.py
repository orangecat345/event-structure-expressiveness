"""Behavioral spectrum of the connected cubic case. No trace enumeration."""
from itertools import combinations,permutations,product
from math import comb
from collections import Counter
from pathlib import Path
import json,sys
from pairgraph import graph,charge
from phasecut import fan,need,solve,switches
from pareto import by_register,prune,price_range,sizes
import prefix
from prefix import horizon,ds
HERE=Path(__file__).resolve().parent

def examples():
    K=[(i,j)for i,j in combinations(range(4),2)if (i,j)!=(0,1)]+[(0,4),(1,4)]
    B=K+[(i+5,j+5)for i,j in K]+[(4,9)]
    P=[tuple(sorted((i,(i+1)%5)))for i in range(5)]+[(i,i+5)for i in range(5)]
    P+=[tuple(sorted((i+5,5+(i+2)%5)))for i in range(5)]
    return sorted(B),sorted(P)

def connected(n,E):
    adj=[set()for _ in range(n)]
    for i,j in E:adj[i].add(j);adj[j].add(i)
    Q=[0];seen=set(Q)
    for i in Q:
        for j in adj[i]:
            if j not in seen:Q.append(j);seen.add(j)
    return len(Q)==n

def cubic(n,E):
    graph(n,E)
    need(len(E)*2==3*n and connected(n,E)and
         all(i==3 for i in Counter(v for t in E for v in t).values()),'connected cubic')

def input_prefix(n,E,seed):
    N,D=fan(n,graph(n,E))
    return horizon.prefix(ds.shortest(N,D),(2,)*(n+1)+(1,)*len(E),seed)[0]

def read(g):
    """Earliest re-registration from causal pasts. No signed phases or costs."""
    past,by=horizon.causal(g)
    owner={v:i for i,xs in by.items()for v in xs}
    clear={v for v,prev in past.items()if not prev}
    mid=[v for v,prev in past.items()if prev==clear]
    n=len(clear)
    need(n>=4 and len(mid)==1,'central event')
    label=owner[mid[0]]
    regs=sorted(owner[v]for v in clear)
    B=sorted(set(by)-set(regs+[label]))
    need(all(len(by[j])==2 for j in regs+[label])and all(len(by[j])==1 for j in B),
         'box')
    X=clear|set(mid)
    need(all(past[by[j][0]]==X for j in B),'fresh returns')
    need(past[by[label][1]]==set(past)-{by[label][1]},'missing final dependencies')
    waits=[past[by[i][1]]-X for i in regs]
    need(all(past[by[i][1]]==X|W and len(W)==3 and
             W<=set(by[b][0]for b in B)for i,W in zip(regs,waits)),'wrong preconditions')
    pairs=[tuple(i for i,W in enumerate(waits)if by[b][0]in W)for b in B]
    need(all(len(t)==2 for t in pairs),'not a pair')
    cubic(n,pairs)
    values=[0]+[min(len(set.union(*S))for S in combinations(waits,k))for k in range(1,n+1)]
    return dict(wait=values,initial=regs,post=label,returns=B,pairs=pairs)

def profile(n,E):
    """Exact boundaries, independent of the phase and GES code paths."""
    F=[n*2]*(n+1)
    for x in range(1<<n):
        t=x.bit_count()
        z=sum(((x>>i)^(x>>j))&1 for i,j in E)
        if z<F[t]:F[t]=z
    return F

def inverse(n,W):
    m=3*n//2
    return [min(max(2*p-2*m+t,s-1-t)for p,s in W)for t in range(1,n)]

def clip(n,F):
    return [min(t,n-t-1,F[t])for t in range(1,n)]

def front(n,A):
    m=3*n//2;W={(m,1):0,(n,n):n}
    for t,b in enumerate(A,1):
        if b<t and b<n-t-1:
            need((b-t)%2==0,'parity')
            W[m+(b-t)//2,t+1+b]=t
    return prune(W)

def join(W,V):
    return prune({(i+a,j+b):(i,j,a,b)for i,j in W for a,b in V})

def cost(W,k):return min(p for p,s in W if s<=k)

def replay(g,detail=False):
    A=read(g)
    n=len(A['initial']);E=A['pairs'];m=len(E)
    rows=graph(n,E)
    names,D=prefix.recover(g)
    pos=A['initial']+[A['post']]+A['returns']
    N,C=fan(n,rows)
    role=[pos.index(x)for x in names]
    need(sorted(C)==sorted((role[i],role[j],d)for i,j,d in D),'pin graph differs')
    F=profile(n,E)
    need([2*x-3*t for t,x in enumerate(A['wait'])]==F,'behavior')
    W=by_register(n,rows)
    need(inverse(n,W)==clip(n,F)and set(front(n,clip(n,F)))==set(W),'bidirectional')
    ties=solve(N,D,n-1,n//2)
    need(ties['minimum']==m*(n-1)+n//2,'linear price')
    for (p,s),x in W.items():
        need((price_range(W,p,s)is not None)==((p,s)in [(n,n),(m,1)]),'interior')
        need(sizes(D,[x[i]for i in role])==(p,s),'lift')
    R=sorted([[p,s,[x[i]for i in role]]for (p,s),x in W.items()])
    counts=physical(n,rows,W) if detail else None
    return dict(**A,actions=names,events=len(g['ebes']['events']),reads=N+len(D),
          external=len(D),boundary=F,profile=clip(n,F),frontier=R,checks=counts,
          price_certificate=ties['proof']if detail else None)

def physical(n,rows,W):
    """Check all legal and illegal columns at both phase lifts of every cut.
    Compute T, F, B outputs independently from the occupied mask and the
    requested signed update vector, including disabled actions.
    """
    m=len(rows);N=n+m+1;U=(1<<n)-1;V=(1<<m)-1
    C=fan(n,rows)[1]
    regs=[sum(1<<(n+1+j)for j,r in enumerate(rows)if r>>i&1)for i in range(n)]
    seen=0;edges=0;tests=0;valid=0
    # For each rephasing, bits are applied first, then the pin inversion tags.
    for (p,s),x in W.items():
        neg=switches(C,x);flip=sum(b<<i for i,b in enumerate(x))
        inputs=[0]*N;signs=[0]*N
        for (i,j,_),a in zip(C,neg):
            inputs[j]|=1<<i;signs[j]|=a<<i
        need(inputs==regs+[U]+[1<<n]*m,'pin order')
        count=0;legal=0
        for Y in range(1<<m):
            blocked=0
            for j,r in enumerate(rows):
                if Y>>j&1:blocked|=r
            free=U^blocked;X=free
            while True:
                expected=(free^X)|(int(X==U and not Y)<<n)|(Y<<(n+1))
                z=X|(Y<<(n+1))
                for h in (0,(1<<N)-1):
                    v=z^flip^h
                    got=0
                    for i in range(N):
                        t=(v^signs[i])&inputs[i]
                        if t==(0 if v>>i&1 else inputs[i]):got|=1<<i
                    need(got==expected,'observable permission')
                    count+=1;legal+=got.bit_count()
                if not X:break
                X=(X-1)&free
        if seen:need(count==seen and edges==legal,'coverage')
        seen=count;edges=legal;tests+=count*N;valid+=legal
    return dict(cuts=seen//2,addresses=seen,legal_per_phase_machine=edges,
                machines=len(W),columns=tests,allowed=valid)

def audit(full=True):
    out={}
    for tag,E,seed in zip(('bridge','petersen'),examples(),(5,811)):
        file=HERE/(tag+'.ges.json')
        g=json.loads(file.read_bytes())
        need(g==input_prefix(10,E,seed),'prefix mismatch')
        q=replay(g,full)
        for seed in range(3):
            t=replay(input_prefix(10,E,seed))
            need(t['boundary']==q['boundary']and t['wait']==q['wait']and
                [r[:2]for r in q['frontier']]==[r[:2]for r in t['frontier']],'transport')
        W={tuple(r[:2]):None for r in q['frontier']}
        need(cost(W,7)==(13 if tag=='bridge'else 15),'hard budget')
        q['mixed']=[]
        V={(0,0):0}
        for k in range(1,19):
            V=join(W,V)
            for K in range(k,10*k+1):
                val=cost(V,K)
                need(0<=9*(val-15*k)+5*(K-k)<45,'rounded envelope')
            q['mixed'].append(cost(V,7*k))
        out[tag]=q
    return out
