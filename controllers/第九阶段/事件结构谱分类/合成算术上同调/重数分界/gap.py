"""Dimension-parametric integer derivation for the strict rate gap.
All counters denote coefficients in inequalities of the form expression >= 0.
Here j is a layer, x represents three proper counts and m(j,x,y) an overlap.
No optimizer, floating point numbers or enumeration of execution words.
"""
from collections import Counter
from itertools import combinations,permutations,product
from threshold import box,cover,prices,need

def edge(x,y):return sum(a>b for a,b in zip(x,y))>=2

def certificate(R):
    R=tuple(R)
    need(len(R)==4 and min(R)>=2,'interior case')
    H=R[:3]
    V=box(H)
    z=prices(R)
    C=len(V)-z['no_cover']
    need(len(V)==z['proper_box'] and sum(cover(x)for x in V)==C,'counts')
    high={y for y in V if sum(a<b for a,b in zip(y,H))>=2}
    need(len(high)==C,'dual boundary')
    P=[x for x in V if not cover(x)]
    edges={(x,y)for x in V for y in high if edge(x,y)}
    incoming={y:set()for y in high}
    outgoing={x:set()for x in V}
    for x,y in edges:
        incoming[y].add((1,x,y));outgoing[x].add((1,x,y))
    need(all(bool(outgoing[x])==cover(x)for x in V)and all(incoming.values()),'nonempty')
    ops=Counter()
    ans=Counter()
    def add(t,k=1):
        need(k>0,'negative multiplier')
        ans.update({i:k*v for i,v in t.items()})
    def cap(U,kind,k=1):
        U=set(U)
        if U:
            t=next(iter(U))
            if kind=='row':need(U<=outgoing[t[1]],'row')
            elif kind=='col':need(U<=incoming[t[2]],'col')
            else:raise ValueError(kind)
        ops[kind]+=k
        add({'r':1},k)
        add({x:-1 for x in U},k)
    def descend(e,f):
        j,x,y=e;l,u,v=f
        need(0<=l<=j<=1 and (x,y) in edges and (u,v) in edges,'invalid transfer')
        need(all(a-c==b-d and a>=c for a,b,c,d in zip(x,y,u,v)),'not a common suffix')
        add({f:1,e:-1} if e!=f else {})
        ops['move']+=1
    # Union of two consecutive layers, all lower noncovers and all higher dual noncovers.
    L=z['packing']
    need(2*len(V)+(R[3]-1)*len(P)==L+C,'union count')
    add({'N':1,'r':-L-C},2)
    add({(1,x,y):1 for x,y in edges},2)
    center=(1,1,1)
    axes={i:{(1,center,tuple(a if i==j else 0 for j in range(3)))
             for a in range(1,H[i]+1)} for i in range(3)}
    def face(i):return {y for y in high if y[i]==H[i]}
    faces=[face(i) for i in range(3)]
    need(sum(map(len,faces))==len(set().union(*faces)),'disjoint faces')
    for y in high-set().union(*faces):cap(incoming[y],'col',2)
    cap(set().union(*axes.values()),'row',2)
    def bound(i,x0):
        # For each face cell, bound its matched mass from below.
        J=[j for j in range(3) if j!=i]
        need(x0[i]==0 and all(1<=x0[j]<=H[j]for j in J),'face origin')
        y0=tuple(H[j] if i==j else x0[j]-1 for j in range(3))
        def front(x):return tuple(0 if i==j else x[j]for j in range(3))
        rows={x for x in V if all(a>=b for a,b in zip(x,x0))and not x[i]}
        cols={y for y in faces[i] if all(a>=b for a,b in zip(y,y0))}
        need(len(cols)==len(rows)and y0 in cols,'face rectangle')
        for y in faces[i]-cols:cap(incoming[y],'col')
        used=set();cent=set()
        for y in cols:
            for e in incoming[y]:
                _,x,_=e
                u=front(x)
                need(u in rows,'orthant')
                if u!=x0:
                    v=tuple(y[j]-(x[i] if i==j else 0) for j in range(3))
                    f=(1,u,v)
                    need(f not in used,'duplicate compressed edge')
                    used.add(f)
                    descend(e,f)
                elif x[i]:
                    v=tuple(H[j]-x[i]+1 if i==j else 0 for j in range(3))
                    f=(1,center,v)
                    need(f in axes[i] and f not in cent,'center projection')
                    cent.add(f)
                    descend(e,f)
                else:need(y==y0,'diagonal')
        for x in rows-{x0}:cap(outgoing[x]&used,'row')
        need(cent==axes[i],'missing center')
        return y0
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        x=tuple(0 if l==i else 1 if l==j else 2 for l in range(3))
        y=bound(i,x);w=bound(j,y)
        need(edge(x,y)and edge(y,w)and not edge(x,w),'cross-layer witness')
        descend((1,x,y),(0,x,y))
        add({'r':1})
        add({(0,x,y):-1,(1,y,w):-1})
        ops['wedge']+=1
    final={i:v for i,v in ans.items() if v}
    need(final=={'N':2,'r':-2*L-1},'unbalanced certificate '+str(list(final.items())[:8]))
    return dict(parameters=R,proper=len(V),edges=len(edges),operations=dict(ops),result=final)

def rotations(limit=7):
    """Check the change of chart independently with actual ordered identity lists."""
    count=0
    for n in range(1,limit+1):
        perms=list(permutations(range(n)))
        for d in range(n+1):
            targets=set()
            for p in perms:
                q=p[d:]+p[:d]
                targets.add(q)
                initial=tuple(1<<x for x in p)
                dest=tuple(1<<x for x in q)
                removed=sum(initial[:d])
                for i in range(d,n+1):
                    need(sum(initial[:i])^removed==sum(dest[:i-d]),'rotate')
                    count+=1
            need(len(targets)==len(perms),'nonuniform chart')
    return count
