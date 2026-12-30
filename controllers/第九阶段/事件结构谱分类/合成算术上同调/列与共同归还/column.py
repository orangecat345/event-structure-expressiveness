"""A stronger integer certificate. No optimizer, network or third-party packages."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from fractions import Fraction
from pathlib import Path
import json,sys
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent))
from transport import projections,charts,perm,cp,P,V,vec,unpack,need,CERT,data
from returns import down
from order import blocks
E,_,T=charts()
U=frozenset(E|T|{(x,)for x in V})

def parse(s):
    lines=s.strip().splitlines()
    z,b=map(int,lines[0].split())
    w=Counter();h=Counter();mu=Counter();K=[];fees=[]
    for line in lines[1:]:
        t,*v=line.split()
        if t=='w':
            x,r=v
            w[vec(x)]+=int(r)
        elif t=='f':
            i,S,r=v
            h[int(i),unpack(S)]+=int(r)
        elif t=='mass':
            S,r=v
            for H in {cp(p,unpack(S))for p in P}:
                need(H not in mu,'duplicate orbit')
                mu[H]=int(r)
        elif t=='K':
            x,S=v
            K.append((vec(x),unpack(S)))
        elif t=='fee':fees.append(int(v[0]))
        else:raise ValueError('unknown instruction')
    need(len(fees)==1,'fee')
    return z,b,w,h,mu,K,fees[0]

def slide(x,C,z):
    # A common chain x -> z removes x[i]-z[i] instances of type i.
    # Rows which lack that many names drop out. Survivors keep their offsets.
    s=tuple(a-b for a,b in zip(x,z))
    need(min(s)>=0,'not a lower row')
    return {tuple(y[i]-s[i]for i in range(4))for y in C if all(a>=b for a,b in zip(y,s))}

def reason(v,w):
    x,C=v;y,D=w
    z=tuple(map(min,x,y))
    if x==y:return 'row' if C!=D else None
    A=slide(x,C,z);B=slide(y,D,z)
    if x==z:return 'descent'if not B<=A else None
    if y==z:return 'descent'if not A<=B else None
    return 'meet'if tuple(sorted(A|B))not in U else None

def legal(K):
    need(K and all(C in U and x in C for x,C in K),'unknown position')
    why=Counter(reason(v,w)for v,w in combinations(K,2))
    need(None not in why,'not exclusive')
    return dict(why)
def check_margins(mu,b,K):
    need(all(C in U and n>0 for C,n in mu.items()),'support')
    degree=Counter();delta=Counter()
    for C,t in mu.items():
        for x in C:degree[x]+=t
        for i in range(4):
            a,d=projections(i,C)
            if len(a)>1:delta[i,a]-=t
            if len(d)>1:delta[i,d]+=t
    need(all(degree[x]==b for x in V)and min(delta.values())>=0,'bad marginal')
    vals=[sum(mu[cp(p,C)]for x,C in K) for p in P]
    return vals

def checks(src=None):
    if src is None:src=(BASE/'column307.txt').read_text(encoding='ascii')
    z,b,w,h,mu,K,fee=parse(src)
    need(z>0 and b>0 and fee>=0 and len(K)==12 and set(w)<=set(V),'data')
    allowed={(i,C)for i in range(4)for C in U if len(C)>=2 and all(x[i]for x in C)}
    need(set(h)<=allowed and min(h.values())>=0,'potential')
    why=legal(K)
    W=Counter();H=Counter();D=Counter()
    for p in P:
        for x,t in w.items():W[perm(p,x)]+=t
        for (i,C),t in h.items():H[((0,)+p).index(i),cp(p,C)]+=t
        for x,C in K:D[cp(p,C)]+=fee
    for i,C in allowed:
        need(all(H[i,C]>=H[i,p]for p in combinations(C,2)),'triangle potential')
    values=Counter()
    for C in U:
        v=sum(W[x]for x in C)-D[C]
        for i in range(4):
            A,B=projections(i,C)
            v+=H[i,B]-H[i,A]
        values[v]+=1
    need(max(values)<=z*len(P),'price exceeded')
    ratio=Fraction(sum(W.values())-fee*len(P),z*len(P))
    vals=check_margins(mu,b,K)
    old=data(CERT)[-1]
    oldvals=check_margins(old,18,K)
    need(max(vals)<=b and ratio==Fraction(sum(mu.values()),b)==Fraction(307,7),'price')
    return dict(rows=len(V),cliques=len(U),top=values[max(values)],legal_projections=len(allowed),
        exclusive=why,positions=len(K),old=oldvals,charges=vals,
        dual=[sum(W.values()),len(P)*fee,z*len(P)],rates=[str(ratio),str(ratio+7)],
        marginal=[sum(mu.values()),b],support=len(mu))

def upper(mu,b):
    """Exact weighted clique check on the positive vertices.
    Each recursion packs weights into independent sets. A clique of
    weight above the budget has to use an uncovered vertex."""
    vertices=[(x,S)for S,v in sorted(mu.items())if v for x in S]
    weights=[mu[S]for x,S in vertices]
    adj=[0]*len(vertices)
    for i,j in combinations(range(len(vertices)),2):
        if reason(vertices[i],vertices[j]):
            adj[i]|=1<<j;adj[j]|=1<<i
    n=len(vertices)
    p=sorted(range(n),key=lambda i:-adj[i].bit_count())
    a=[sum(1<<j for j,t in enumerate(p)if adj[i]>>t&1)for i in p]
    w=[weights[i]for i in p]
    nodes=0
    def check(pool,T):
        nonlocal nodes
        nodes+=1
        need(T>=0,'overweight clique')
        if not pool:return
        rem=w.copy()
        open_set=pool;cap=T
        while open_set and cap:
            scan=open_set;pack=[]
            while scan:
                k=scan&-scan;i=k.bit_length()-1
                pack.append(i)
                scan&=~(a[i]|k)
            step=min(cap,min(rem[i]for i in pack))
            for i in pack:
                rem[i]-=step
                if not rem[i]:open_set^=1<<i
            cap-=step
        while open_set:
            k=open_set&-open_set;i=k.bit_length()-1
            pool^=k
            check(pool&a[i],T-w[i])
            open_set^=k
    check((1<<n)-1,b)
    return dict(tags=n,edges=sum(x.bit_count()for x in a)//2,nodes=nodes,ceiling=b)

def named():
    """One coherent family of charts per root. Check that the prescribed
    words commute, and that every projected row survives as predicted."""
    def mask(x,r):
        return sum((3 if k==2 else (1+((r>>i)&1))*k)<<(2*i) for i,k in enumerate(x))
    # r encodes the first return to be removed at count two.
    def at(x,r):return r^sum(1<<i for i,k in enumerate(x)if k==1)
    def row(x,r):return mask(x,at(x,r))
    n=0;p=0
    for r,x in product(range(16),V):
        i0=at(x,r)
        for j,k in enumerate(x):
            if k==0:continue
            y=down(x,j)
            need(at(y,r)==(i0^(1<<j)),'wrong chart')
            cmd=1<<(2*j+((i0>>j)&1))
            need(row(x,r)^cmd==row(y,r),'wrong pending bit')
            n+=1
            for v in V:
                a=mask(v,i0)
                need(bool(a&cmd)==(v[j]>0),'wrong domain')
                if v[j]:
                    need(a^cmd==mask(down(v,j),at(y,r)),'wrong offset')
                    p+=1
    need(all(len({at(x,r)for r in range(16)})==16 for x in V),'not uniform')
    return dict(arrows=n,translations=p)

if __name__=='__main__':
    print(json.dumps(checks(),indent=2))
