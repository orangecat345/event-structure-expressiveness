"""Certificate for the history price of the clock context, and the
coordinate tests used in its order-erased direct-product theorem.
"""
from itertools import product,combinations
from collections import Counter
from live import machine,need

def cover(p):
    D,A=machine(p)
    S=[]
    # A mixed pair on output 0. The first bridge sends it to two adjacent
    # phases of lane 0 on output 1. It never uses the second bridge jointly.
    for j in range(p):
        S.extend([{(0,0,j),(0,1,(j-1)%p)},
                  {(1,0,j),(1,0,(j-1)%p)},
                  {(1,1,j)}])
    need(len(S)==3*p and set.union(*S)==set(D),'cover')
    step={}
    for k,H in enumerate(S):
        need(len({t[0]for t in H})==1,'wrong colour')
        for i,a in enumerate(A):
            dest={a[t]for t in H if t in a}
            if dest:
                candidates=[j for j,G in enumerate(S)if dest<=G]
                need(candidates,'no closure')
                step[k,i]=candidates[0]
    reached={t:set()for t in D};start=(0,0,0)
    reached[start].add(0);queue=[(start,0)]
    for t,k in queue:
        need(t in S[k],'lost support')
        for i,a in enumerate(A):
            if t in a:
                u=a[t];j=step[k,i]
                if j not in reached[u]:
                    reached[u].add(j);queue.append((u,j))
    need(all(reached.values()) and len({k for t,k in queue})==3*p,'not reachable')
    return dict(states=len(S),used_transitions=len(step),pairs=len(queue),
                width=max(map(len,reached.values())))

def tests(p):
    D,A=machine(p)
    def edge(i,j,u,v):
        return any(a.get(i)==u and a.get(j)==v for a in A)
    def blocked(i,j):return i[0]!=j[0] or any(a[i][0]!=a[j][0]for a in A if i in a and j in a)
    def move(i,z):return (i[0],i[1],(i[2]+z)%p)
    why=Counter()
    for x,y in combinations(D,2):
        need(A[0][x]==move(x,1) and A[0][y]==move(y,1),'rotation')
        if x[0]!=y[0]:
            why['report']+=1;continue
        b,t,j=x;_,s,r=y
        a,c=move(x,-j),move(y,-j)
        if t==s:
            h=min((r-j)%p,(j-r)%p)
            if h<=2:
                v=h*(3 if h==1 else 2)
                need(3<=v<=p-3 and blocked(a,move(a,v)),'period not excluded')
                why['period']+=1
            else:
                need(blocked(a,c),'missing same lane test')
                why['far']+=1
        elif (j-r)%p in (1,2):
            need(t==0 and s==1 and edge(a,c,(1-b,0,0),(1-b,0,c[2])),'missing bridge')
            why['bridge']+=1
        else:
            need(blocked(a,c),'missing mixed test')
            why['different']+=1
    return dict(why)

def bounds(p,n,r,window=False):
    need(type(p)is int and type(n)is int and type(r)is int and p>=7 and 0<=n<=r,'0 <= copies <= contexts')
    v=44 if window else 51
    price=v**n*(4*p)**r
    return dict(copies=n,contexts=r,states=price,bits=(price-1).bit_length())
