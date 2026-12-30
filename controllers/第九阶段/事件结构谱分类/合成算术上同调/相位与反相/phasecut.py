"""Minimize negative pins and shared negative rails on a signed update graph.
No roles, cell templates, simulators or external optimization libraries.
An edge is (source, destination, input_is_inverted).
"""
from itertools import product,combinations
from collections import deque
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from basis import need

def validate(n,edges):
    need(type(n)is int and n>0,'empty graph')
    for i,j,d in edges:
        need(all(type(x)is int for x in (i,j,d))and 0<=i<n and 0<=j<n
             and i!=j and d in (0,1),'invalid signed edge')
    # Parallel and antiparallel pins, if present, retain separate identities.

def gauge(n,edges,targets):
    """Zero all signs except possibly edges ending in targets.
    On failure return an odd undirected cycle of edge indices.
    """
    adj=[[]for _ in range(n)]
    for a,(i,j,d)in enumerate(edges):
        if j not in targets:
            adj[i].append((j,d,a));adj[j].append((i,d,a))
    Q=[];color=[-1]*n;up={}
    def path(i):
        L=[]
        while i in up:
            i,e=up[i];L.append(e)
        return L
    for r in range(n):
        if color[r]>=0:continue
        color[r]=0;Q=[r]
        for i in Q:
            for j,d,a in adj[i]:
                if color[j]<0:
                    up[j]=(i,a)
                    color[j]=color[i]^d;Q.append(j)
                elif color[j]!=color[i]^d:
                    L=path(i);R=path(j)
                    while L and R and L[-1]==R[-1]:L.pop();R.pop()
                    cycle=L+list(reversed(R))+[a]
                    need(sum(edges[e][2]for e in cycle)%2,'even witness')
                    return None,cycle
    return color,None

def select(n,edges,cap=1):
    """Find a smallest set of receivers to split, or refuse beyond cap."""
    validate(n,edges)
    need(type(cap)is int and cap>=0,'negative receiver budget')
    for k in range(min(cap,n)+1):
        for H in combinations(range(n),k):
            h,_=gauge(n,edges,H)
            if h is not None:return list(H),h
    raise ValueError('no balancing receiver set within cap')

def switches(edges,x):
    return [d^x[i]^x[j]for i,j,d in edges]

def bill(edges,x,p,c):
    neg=[k for k,r in enumerate(switches(edges,x))if r]
    rails=sorted({edges[k][0]for k in neg})
    return dict(cost=sum(p[k]for k in neg)+sum(c[i]for i in rails),
                pins=len(neg),sources=len(rails),negative=neg,rails=rails)

def network(n,edges,p,c,H,h,t):
    """0 = source side, 1 = sink side. Each non-fixed vertex gets index 2+i.
    Return transformed pair endpoints so a verifier can lift a cut to phases.
    """
    need(len(p)==len(edges)and len(c)==n and all(type(w)is int and w>=0 for w in (*p,*c)),
         'nonnegative integer weights required')
    need(len(H)==len(t) and len(set(H))==len(H)and all(i in range(n)for i in H)
         and len(h)==n and all(x in (0,1)for x in (*h,*t)),'split or gauge')
    fixed=dict(zip(H,t))
    heads=[fixed.get(i,2+i)for i in range(n)]
    M=1+sum(p)+sum(c);arcs=[];pairs=[]
    groups=[{v}for v in heads]
    def edge(i,j,w):
        if w and i!=j:arcs.append((i,j,w))
    for k,(i,j,d)in enumerate(edges):
        a,b=heads[i],heads[j]
        if d^h[i]^h[j]:
            need(j in fixed,'unbalanced sign')
            b^=1
        pairs.append((a,b));groups[i].add(b)
        edge(a,b,p[k]);edge(b,a,p[k])
    size=n+2
    for i,S in enumerate(groups):
        if not c[i] or len(S)<2:continue
        if len(S)==2:
            a,b=sorted(S)
            edge(a,b,c[i]);edge(b,a,c[i])
            continue
        # A split hyperedge costs c[i] exactly once.
        x,y=size,size+1;size+=2
        for a in sorted(S):
            edge(a,x,M);edge(y,a,M)
        edge(x,y,c[i])
    return size,arcs,heads,pairs

def flow(N,E):
    """Integral breadth-first augmentations. No recursion limit."""
    adj=[[]for _ in range(N)]
    v=[];res=[]
    for i,j,c in E:
        adj[i].append(len(v));adj[j].append(len(v)+1)
        v.extend((j,i));res.extend((c,0))
    val=0
    while True:
        prev=[-1]*N;prev[0]=-2;Q=[0]
        for i in Q:
            for a in adj[i]:
                if res[a] and prev[v[a]]==-1:
                    prev[v[a]]=a;Q.append(v[a])
            if prev[1]>=0:break
        if prev[1]<0:break
        path=[];i=1
        while i:
            a=prev[i];path.append(a);i=v[a^1]
        t=min(res[a]for a in path)
        for a in path:
            res[a]-=t;res[a^1]+=t
        val+=t
    R=[1];seen=set(R)
    for i in R:
        for a in adj[i]:
            if res[a^1]and v[a] not in seen:
                seen.add(v[a]);R.append(v[a])
    need(not set(Q)&seen,'augmenting path')
    return dict(value=val,positive=[[i,f]for i,f in enumerate(res[1::2])if f],
                near=sorted(Q),far=sorted(set(range(N))-seen))

def verify_flow(n,E,w):
    """Conservation and two matching cuts, plus extremality by residual closures."""
    b=[0]*n;Q=[[]for _ in b];R=[[]for _ in b]
    from_list=w['positive'];F=dict(from_list)
    need(len(F)==len(from_list)and all(type(e)is int and 0<=e<len(E)
         and type(f)is int and f>0 for e,f in from_list),'flow index')
    for a,(i,j,c)in enumerate(E):
        f=F.get(a,0)
        need(0<=f<=c,'capacity')
        b[i]+=f;b[j]-=f
        if f<c:Q[i].append(j);R[j].append(i)
        if f:Q[j].append(i);R[i].append(j)
    l=w['value']
    need(b==[l,-l]+[0]*(n-2),'unbalanced flow')
    for source,A,key in ((0,Q,'near'),(1,R,'far')):
        q=[source];S=set(q)
        for v in q:
            for u in A[v]:
                if u not in S:q.append(u);S.add(u)
        if source:S=set(range(n))-S
        need(0 in S and 1 not in S and sorted(S)==w[key],'bad extremal cut')
        need(sum(c for i,j,c in E if i in S and j not in S)==l,'duality gap')
    return l

def prices(n,E,p,c):
    def expand(w,k):return [w]*k if type(w)is int else list(w)
    return expand(p,len(E)),expand(c,n)

def cases(n,edges,H,h,p,c):
    for a in product((0,1),repeat=max(0,len(H)-1)):
        t=[0,*a]if H else []
        yield t,network(n,edges,p,c,H,h,t)

def solve(n,edges,p=1,c=0,cap=1):
    p,c=prices(n,edges,p,c)
    H,h=select(n,edges,cap)
    cert=dict(receivers=H,gauge=h,runs=[dict(assignment=t,flow=flow(N,E))
         for t,(N,E,V,K)in cases(n,edges,H,h,p,c)])
    return dict(**inspect(n,edges,cert,p,c),proof=cert)

def inspect(n,edges,cert,p=1,c=0):
    validate(n,edges)
    p,c=prices(n,edges,p,c)
    H,h=cert['receivers'],cert['gauge']
    need(H and len(cert['runs'])==2**(len(H)-1)or
         not H and len(cert['runs'])==1,'missing case')
    choices=[]
    for (t,(N,E,V,K)),run in zip(cases(n,edges,H,h,p,c),cert['runs']):
        f=run['flow']
        need(t==run['assignment'],'assignment mismatch')
        val=verify_flow(N,E,f)
        for tag in ('near','far'):
            S=set(f[tag]);x=[int(z not in S)^u for z,u in zip(V,h)]
            neg=switches(edges,x)
            need(neg==[int((i in S)!=(j in S))for i,j in K],'bad rephasing')
            z=bill(edges,x,p,c)
            need(z['cost']==val,'price mismatch')
            choices.append(dict(**z,phase=x,cut=tag,assignment=t))
    best=min(k['cost']for k in choices)
    opts=[row for row in choices if row['cost']==best]
    return dict(minimum=best,solution=min(opts,key=lambda z:(z['pins'],z['sources'],z['phase'])),
                extremes=opts,all_zero=bill(edges,[0]*n,p,c))

def fan(n,rows):
    need(n>=1 and len(rows)>0 and all(type(r)is int and 0<=r<(1<<n)for r in rows),
         'one or more requests and returns')
    full=0;edges=[(i,n,0)for i in range(n)]
    for j,row in enumerate(rows,n+1):
        edges.append((n,j,0))
        if not row:edges.append((j,n,1))
        full|=row
        edges.extend((j,i,1)for i in range(n)if row>>i&1)
    edges.extend((n,i,1)for i in range(n)if not full>>i&1)
    return n+len(rows)+1,edges
