"""Exact worst number of W probes for 1..5 returns and for n<=4 with no rank promises.
All probes use the minimum uniform width. No returned identity is observed.
"""
from itertools import combinations_with_replacement
from collections import Counter
from functools import lru_cache
from basis import masks,need,price,Plan
import json

def bound(n,m):
    need(1<=n<=256 and 1<=m,'parameters')
    return sum(min(m,1<<j) for j in range(n))

def adversary(n,m):
    k=min(n,m)
    return k*n-k*(k-1)//2

def exact(n,m):
    need(min(n,m)>=1,'parameters')
    if n<=3:return bound(n,m)
    if m<=3:return adversary(n,m)
    if n==4:return 11 if m<=5 else 12 if m==6 else 14 if m==7 else 15
    if m<=5:return adversary(n,m)
    raise ValueError('this exact decision theorem is only for m<=5 or n<=4')

def population(m,sizes):
    """Sorted D_b=I-L_b, generated once by each vector of column totals."""
    Z={(0,)*m}
    for j,v in enumerate(sizes):
        P=[x for x in range(1<<m) if x.bit_count()==v]
        Z={tuple(sorted(x|(((t>>i)&1)<<j) for i,x in enumerate(row))) for row in Z for t in P}
    return sorted(Z)

def answers(points,words):
    R=[]
    for s in points:
        g={}
        for j,D in enumerate(words):
            a=sum(t&s==s for t in D)
            g[a]=g.get(a,0)|1<<j
        R.append(tuple(sorted(g.items())))
    return R

def choose(words,points,b,first=()):
    """Decision on a finite promise. n=4 lower uses the same recurrence,
    all 15 nonempty queries and no constraints on the first question.
    """
    A=answers(points,words)
    @lru_cache(None)
    def go(V,c):
        if V&(V-1)==0:return -2
        if c==0:return -1
        choices=[]
        for i,P in enumerate(A):
            bins=[R&V for _,R in P if R&V]
            if len(bins)<=1:continue
            bins.sort(key=int.bit_count,reverse=True)
            choices.append((bins[0].bit_count(),-len(bins),i,bins))
        if not choices:return -1
        if V.bit_count()>max(-x[1]for x in choices)**c:return -1
        for s in first:
            j=points.index(s)
            v=[u for u in choices if u[2]==j]
            if v:
                choices=v
                break
        for _,_,i,bins in sorted(choices):
            if all(go(t,c-1)!=-1 for t in bins):return i
        return -1
    root=(1<<len(words))-1
    if go(root,b)==-1:
        k=go.cache_info().currsize
        go.cache_clear()
        return None,k
    def extract(V,c):
        i=go(V,c)
        if i==-2:return tuple(words[V.bit_length()-1])
        need(i>=0 and c>0,'incomplete decision')
        return [points[i],{v:extract(R&V,c-1)for v,R in A[i]if R&V}]
    z=extract(root,b)
    tested=go.cache_info().currsize
    go.cache_clear()
    return z,tested

@lru_cache(None)
def decision(m,sizes):
    n=len(sizes)
    W=population(m,sizes)
    pts=list(t for t in masks(n,m.bit_length()) if t.bit_count()>=2)
    # If everyone picks two or three of five slots, start with a star of pairs.
    first=tuple((1<<i)|1 for i in range(1,n)) if m==5 and set(sizes)<={2,3} else ()
    z,c=choose(W,pts,exact(n,m)-n,first)
    need(z is not None,'did not meet upper bound '+str([m,sizes]))
    return z,len(W),c

def profiles():
    for m,n in [(4,5),(5,4),(5,5),(6,4)]:
        for sizes in combinations_with_replacement(range(1,m),n):
            yield m,sizes

def append(D,j,read):
    P=Counter(D)
    # Prefix word here denotes D, whereas Plan indexes its bitwise complement.
    u=(1<<j)-1
    B=Plan({x^u for x in P})
    z=B.invert({t:read(t|1<<j) for t in B.B})
    ans=[]
    for x,r in P.items():
        v=z[u^x]
        need(0<=v<=r,'invalid population split')
        ans.extend([x]*(r-v)+[x|1<<j]*v)
    return sorted(ans)

def first(n,m,read):
    if not n:return [0]*m
    if n<4 or m<4 or (m,n)==(4,4) or m>=7:
        D=[0]*m
        for j in range(n):D=append(D,j,read)
        return D
    a=[read(1<<i)for i in range(n)]
    cols=sorted((v,i) for i,v in enumerate(a) if 0<v<m)
    def lift(t):return sum(1<<i for j,(_,i) in enumerate(cols)if t>>j&1)
    common=sum(1<<i for i,t in enumerate(a) if t==m)
    if len(cols)<n:
        D=first(len(cols),m,lambda s:read(lift(s)))
    else:
        z=decision(m,tuple(t for t,_ in cols))[0]
        while type(z) is list:
            v=read(lift(z[0]))
            need(v in z[1],'impossible answer')
            z=z[1][v]
        D=z
    return sorted(lift(t)|common for t in D)

def solve(n,m,read):
    """The callback reads the number of D_b containing a nonempty mask.
    Callers cache queries, since singletons may have already been measured.
    """
    exact(n,m)
    k=min(n,5)
    D=first(k,m,read)
    for j in range(k,n):D=append(D,j,read)
    return D

def tree_audit():
    import hashlib
    h=hashlib.sha256()
    counts=Counter();depth=Counter()
    nr=0
    for m,S in profiles():
        n=len(S)
        z,k,_=decision(m,S)
        h.update(json.dumps([m,S,z],separators=(',',':')).encode())
        W=population(m,S)
        need(k==len(W),'population')
        nr+=1
        for target in W:
            data={}
            def read(s):
                if s not in data:data[s]=sum(t&s==s for t in target)
                return data[s]
            R=solve(n,m,read)
            need(R==list(target) and len(data)<=exact(n,m)and
                all(1<=s.bit_count()<=min(n,m.bit_length())for s in data),'tree replay')
            counts[f'{m}/{n}']+=1
            depth[len(data)]+=1
    need(nr==182 and sum(depth.values())==25570,'test total')
    return dict(profiles=nr,words=dict(counts),calls=dict(depth),decisions=h.hexdigest())

def hard4():
    W=list(combinations_with_replacement(range(16),4))
    z,c=choose(W,list(range(1,16)),10)
    need(z is None and len(W)==3876,'4 x 4 lower')
    return dict(budget=10,queries=15,systems=len(W),possible=False,nodes=c)

def local_lower():
    # n=4 m=5. Every singleton, pair and the triple 7 is essential at this D.
    t=[1,2,4,7,8]
    neighbors={}
    def add(i,A,B):
        y=list(t)
        for v in A:y.remove(v)
        y.extend(B)
        diff=[j for j in range(16)if
            sum((x&j)==j for x in y)!=sum((x&j)==j for x in t)]
        need(diff==[i],'witness does not isolate the test')
        neighbors[i]=sorted(y)
    for i in [1,2,4,8]:
        add(i,[i],[0])
        for j in [1,2,4,8]:
            if j<i:add(i|j,[i,j],[0,i|j])
    add(7,[1,2,4,7],[0,3,5,6])
    need(len(neighbors)==11,'lower for five')
    return dict(D=t,others=neighbors)
