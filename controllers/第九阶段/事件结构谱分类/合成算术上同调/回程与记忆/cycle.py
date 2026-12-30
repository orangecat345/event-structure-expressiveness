"""Exact core of the named cyclic tasks, then controlled choices on early T.
Bit and action order d0,d1,a0,a1,b0,b1,c0,c1,T0,T1,T2,F. No cut queries.
"""
from collections import Counter,defaultdict,deque
from itertools import combinations,product
from math import comb
from functools import lru_cache
from pathlib import Path
import sys,json
from certificate import (P,V,obs,named,need,name,rotate)
sys.path.insert(1,str(Path(__file__).resolve().parent.parent))
from order import blocks

def missing(i):return 3-i
def flags(x):
    X,Y=x
    return 7^(X|obs[Y]),int(X==7)
def report(x,J):return flags(x)+(x[0]&J,)
def edges(x):
    X,Y=x
    T,F=flags(x)
    for j in range(8):
        if Y>>j&1:yield j,(X,Y^(1<<j))
    for i in range(3):
        if T>>i&1:yield 8+i,(X|1<<i,Y)
    if F:yield 11,(0,255)

ALL=[(X,Y)for X in range(8)for Y in range(256)if not X&obs[Y]]
START=(0,0)
E={x:dict(edges(x))for x in ALL}
def closure(graph):
    seen={START};queue=deque([START])
    while queue:
        for y in graph[queue.popleft()]:
            if y not in seen:queue.append(y);seen.add(y)
    return seen
def strong():
    back={v:[]for v in ALL}
    for x in ALL:
        for y in E[x].values():back[y].append(x)
    need(closure({x:m.values()for x,m in E.items()})==closure(back)==set(ALL),'not strongly connected')
    need(len(ALL)==272 and sum(map(len,E.values()))==1058,'physical graph')
    return dict(cuts=len(ALL),arrows=sum(map(len,E.values())))
def vec(y):return tuple((y>>(2*i)&3).bit_count()for i in range(4))
def mixed(i,m):
    need(m in (1,2,3),'mixed identity')
    return 1<<i,m<<(2*missing(i))
def incompatible(x,y,J):
    X,A=x;Y,B=y
    u=X|obs[A&~B];v=Y|obs[B&~A]
    return (u!=v or bool(A&~B)!=bool(B&~A)or (X&J)!=(Y&J))

@lru_cache(None)
def patterns():
    return sorted({tuple(sorted(rotate(c,p)for c in blocks(43)))for p in P})

class Core:
    def __init__(self,J=0,orient=0):
        self.J=J;self.orient=orient
        g=patterns()[orient]
        lab=defaultdict(set)
        for k,c in enumerate(g):
            for row in c:lab[row].add(k)
        S={(0,y):lab[vec(y)]for y in range(256)}
        S.update({(x,0):{42+x}for x in range(1,8)})
        n=50
        for i in range(3):
            if J>>i&1:
                for m in (1,2,3):S[mixed(i,m)]={n+(m==3)}
                n+=2
        need(set(S)=={x for x in ALL if not all(x)or x[0]&J},'core domain')
        for x,y in combinations(S,2):
            if x[0]or y[0]:
                need(incompatible(x,y,J)==(not (S[x]&S[y])),'special separation')
        need(n==50+2*J.bit_count(),'local price')
        labels=list(range(n))
        pred=[[]for _ in labels]
        for x,t in S.items():
            for k in t:pred[k].append(x)
        delta=[{}for _ in labels];out=[]
        for k in labels:
            values={report(x,J)for x in pred[k]}
            need(len(values)==1,'ambiguous readout')
            out.append(values.pop())
            for a in range(12):
                images=[S[E[x][a]]for x in pred[k]if a in E[x]and E[x][a]in S]
                if not images:continue
                dest=set.intersection(*images)
                need(len(dest)==1,'undetermined core update')
                delta[k][a]=dest.pop()
        self.S=S;self.n=n;self.labels=labels;self.pred=pred;self.out=out;self.delta=delta
        self.init=next(iter(S[START]))
        self.branches={}
        for i in range(3):
            if J>>i&1:continue
            a=2*missing(i)
            Z=tuple(k for k in labels if out[k]==(0,0,0)and a not in delta[k])
            W=tuple(k for k in labels if out[k]==(0,0,0)and delta[k].get(a)in Z)
            link={k:delta[k][a]for k in W}
            need(len(Z)==len(W)==len(set(link.values())) in (1,6),'exceptional counts')
            need(all((a in d)==(a+1 in d)and d.get(a)==d.get(a+1)for d in delta[:43]),
                 'named return asymmetry')
            s=tuple(next(iter(S[0,m<<a]))for m in (1,2,3))
            need(s[0]==s[1]!=s[2]and all(len(S[0,m<<a])==1 for m in (1,2,3)),
                 'early T source')
            self.branches[i]=dict(Z=Z,W=W,link=link,one=s[0],two=s[2])
        self.exceptional=[i for i,z in self.branches.items()if len(z['Z'])==6]
        need(len(self.exceptional)<=1,'two exceptional types')
        self.fixed()
    def fixed(self):
        graph={(x,t):[]for x,T in self.S.items()for t in T}
        seen={(START,self.init)};queue=deque(seen)
        for (x,t),items in graph.items():
            for a,y in E[x].items():
                if y in self.S:items.append((y,self.delta[t][a]))
        while queue:
            for z in graph[queue.popleft()]:
                if z not in seen:seen.add(z);queue.append(z)
        need(set(graph)==seen,'unreachable core pair')
        # Reach every base pair by returns only, just after the first F.
        first={((0,255),next(iter(self.S[0,255])))}
        for y in range(255,-1,-1):
            for t in self.S[0,y]:
                need(((0,y),t)in first,'requires a second round')
                first.update((v,self.delta[t][a])for a,v in E[0,y].items()if a<8)
        need(len(first)==264 and max(map(len,self.S.values()))==2,'unexpected base width')
        self.core_stats=dict(pairs=len(seen),edges=sum(map(len,graph.values())),first=len(first))

def onto(L,r):return sum((-1)**i*comb(r,i)*(r-i)**L for i in range(r+1))

def enumerate_b(Z,W,link):
    for r in range(1,len(Z)+1):
        for B in combinations(Z+W,r):
            leaves=tuple(z for z in Z if z not in B)
            if leaves and all(link[w]in leaves for w in B if w in W):
                yield B,leaves

def extensions(L,k):
    """Count for a single unreported lane in an oriented component."""
    need(k in (1,6)and L>0,'extension parameters')
    return sum(comb(k,t)*comb(k-t,v)*onto(L,t+v)*(k-t)**(L*(1+2*t))
               for t in range(k)for v in range(k-t+1)if 0<t+v<=L)
def number(Js):
    # For printed examples only. The closed form itself does not require expansion.
    from math import prod
    ns=[50+2*J.bit_count()for J in Js];N=prod(ns)
    return prod(J.bit_count()+(3-J.bit_count())*extensions(N//n,6)
                for n,J in zip(ns,Js))

def audit():
    results=[]
    for J in range(8):
        local=[]
        for o in range(3):
            c=Core(J,o)
            for a,b in c.branches.items():
                Z,W,h=b['Z'],b['W'],b['link']
                options=list(enumerate_b(Z,W,h))
                for L in (1,2,3,5,9,50):
                    price=sum(onto(L,len(B))*len(leaf)**(L*(1+2*len(set(Z)&set(B))))
                              for B,leaf in options)
                    need(price==extensions(L,len(Z)),'binomial mismatch')
            local.append(c.exceptional)
        need(sorted(i for s in local for i in s)==[i for i in range(3)if not J>>i&1],
             'orientation correspondence')
        results.append(dict(J=J,states=c.n,core=c.core_stats,exceptional=local,count=number([J])))
    need(extensions(1,1)==1 and extensions(1,6)==786 and number([0])==2358,'single table count')
    value=str(number([0,0]))
    return dict(graph=strong(),core=results,double_digits=len(value),
                double_first_last=[value[:30],value[-30:]])
if __name__=='__main__':print(json.dumps(audit(),indent=2))
