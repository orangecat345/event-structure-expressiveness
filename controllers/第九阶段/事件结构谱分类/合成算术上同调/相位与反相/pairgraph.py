"""Simple supports of size two. Exact prices, CLIQUE reduction and tests."""
from itertools import combinations,product
from math import comb
from collections import Counter
from pareto import by_register,need,prune,price_range

def graph(n,E):
    need(n>=2 and all(0<=i<j<n for i,j in E)and len(set(E))==len(E),'not simple')
    return [(1<<i)|(1<<j)for i,j in E]

def charge(n,E,X):
    """No isolated vertices. Optimal B phases are implicit."""
    inside=sum((i in X and j in X)for i,j in E)
    crossing=sum((i in X)!=(j in X)for i,j in E)
    return len(E)+len(X)-inside,len(X)+crossing+int(inside+crossing<len(E))

def reduce_clique(n,E,k):
    graph(n,E)
    need(1<=k<=n,'k')
    e=len(E);g=2*e+n+4
    out=[(i*g+a,i*g+b)for i in range(n)for a,b in combinations(range(g),2)]
    degree=[0]*n
    for i,j in E:
        out.append((i*g+degree[i],j*g+degree[j]))
        degree[i]+=1;degree[j]+=1
    need(max(degree)<g and len(set(out))==len(out),'not simple')
    p=len(out)+k*g-k*comb(g,2)-comb(k,2)
    s=k*g+e+1
    need(p>0 and s>0,'caps')
    return n*g,out,p,s,g

def reduction_audit():
    counts=Counter()
    for n in range(2,5):
        for indicators in product(range(2),repeat=comb(n,2)):
            E=[e for e,b in zip(combinations(range(n),2),indicators)if b]
            e=len(E)
            for k in range(1,n+1):
                N,A,P,S,g=reduce_clique(n,E,k)
                degree=Counter(i for edge in A for i in edge)
                need(len(degree)==N and set(degree.values())<={g-1,g},'regularity')
                need((g-3)>2*e and g-1>e+1 and g>e+1,'strict margins')
                # If x < kg, the edge bound rules out the pin cap.
                for x in range(k*g):
                    need(2*(len(A)+x-e-P)>(g-1)*x,'small set fails')
                # Any split cluster with x>=kg fails the source cap.
                for a in range(1,g):
                    need(k*g+a*(g-a)>S,'mixed cluster')
                need((k+1)*g>S,'too many full clusters')
                for C in combinations(range(n),k):
                    X=set(t for i in C for t in range(i*g,(i+1)*g))
                    p,s=charge(N,A,X)
                    need((p<=P and s<=S)==all(x in E for x in combinations(C,2)),
                         'reduction')
                    counts['candidates']+=1
                counts['inputs']+=1
                counts['registers']+=N;counts['returns']+=len(A)
    return dict(counts)

def small(limit=5):
    stats=Counter()
    for n in range(2,limit+1):
        for indic in product((0,1),repeat=comb(n,2)):
            E=[e for e,b in zip(combinations(range(n),2),indic)if b]
            if len({i for e in E for i in e})!=n:continue
            A={}
            for k in range(n+1):
                for S in combinations(range(n),k):A[charge(n,E,S)]=S
            W=prune(A)
            ref=by_register(n,graph(n,E))
            need(set(W)==set(ref),'frontier')
            adj=[[]for i in range(n)]
            for i,j in E:adj[i].append(j);adj[j].append(i)
            seen=set();p=0
            for i in range(n):
                if i in seen:continue
                q=[i];seen.add(i)
                for j in q:
                    for z in adj[j]:
                        if z not in seen:q.append(z);seen.add(z)
                p+=min(len(q),sum(len(adj[j])for j in q)//2)
            need(p==min(x for x,y in W),'component price')
            stats['simple']+=1;stats['sets']+=1<<n
    return dict(stats)
if __name__=='__main__':
    print(small())
    print(reduction_audit())
