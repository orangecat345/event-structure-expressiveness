"""Independent lane permutations. Check integer certificates for joint coding.
No LP or MIP solver is needed here. Bit 0 is a (d-label averaged separately).
"""
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations,permutations,product
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(1,str(HERE.parent))
from basis import need
from order import U,named,V,unpack
P=tuple((0,)+p for p in permutations((1,2,3)))
def perm(k,p):
    return sum(((k>>(a-1))&1)<<j for j,a in enumerate(p[1:]))
def block(g,p):return tuple(tuple(x[t]for t in p)for x in g)
def flip(k,i):return k if not i else k^(1<<(i-1))
def shift(v,p):return sum(((v>>(2*j))&3)<<(2*i)for i,j in enumerate(p))
@lru_cache(None)
def orbit(k,i,g):
    return tuple(sorted({(perm(k,p)^b,p.index(i)if i>=0 else i,block(g,p))
                         for p in P for b in (0,7)}))
def key(k,i,g):return orbit(k,i,g)[0]

@lru_cache(None)
def graphs(h):
    need(h in (3,6),'group')
    def square(p):return tuple(p[i]for i in p)
    action=[[shift(m,p)for m in range(256)]for p in P
            if p!=P[0]and (h==6 or square(p)!=P[0])]
    need(len(action)==h-1,'subgroup')
    # If a permutation fixes one member of a code, it must fix that code.
    # Test both directions after every common suffix, on the actual names.
    @lru_cache(None)
    def allowed(a,b):
        if U[a&~b]!=U[b&~a]:return False
        for op in action:
            if op[a]==a and U[b&~op[b]]!=U[op[b]&~b]:return False
            if op[b]==b and U[a&~op[a]]!=U[op[a]&~a]:return False
        w=a&b
        while w:
            v=w&-w
            if not allowed(a^v,b^v):return False
            w-=v
        return True
    C={}
    for k in range(8):
        E=None
        for d in (1,2):
            labels=(d,)+tuple(1+((k>>i)&1)for i in range(3))
            row={x:named(x,labels)for x in V}
            e={(x,y)for x,y in combinations(V,2)if allowed(row[x],row[y])}
            need(all(x[0]<y[0] for x,y in e),'layers')
            need(E is None or E==e,'asymmetric d flips')
            E=e
        triangles={(x,y,z)for x,y in E for z in V if (y,z)in E and (x,z)in E}
        C[k]=frozenset({(x,)for x in V}|E|triangles)
    for k in C:
        for g in C[k]:
            need(all(f in C[j]for j,_,f in orbit(k,-2,g)),'orientation of chart')
    return C

def pairkey(k,i,g):
    x=key(k,-2,g)
    y=key(flip(k,i),-2,g)
    return (x,y,1) if x<y else (y,x,-1 if x>y else 0)
def adjustments(k,g):
    # Each common occurrence contributes on both sides, with opposite signs.
    for n in range(2,len(g)+1):
        for p in combinations(g,n):
            for i in range(1,4):
                if all(x[i]!=1 for x in p):
                    u,v,e=pairkey(k,i,p)
                    if e:yield (u,v),e

def read(h):
    raw=(HERE/('balanced%d.txt'%h)).read_text(encoding='ascii')
    a,b=raw.split('PRIMAL ')
    cap=0;w=Counter();pot=Counter();mu=Counter();common=Counter()
    def put(D,t,v):
        need(v!=0 and t not in D,'duplicate or zero')
        D[t]=v
    def entry(t):
        k,i,g=int(t[0]),int(t[1]),unpack(t[2])
        need(0<=k<8 and -2<=i<=3 and key(k,i,g)==(k,i,g),'orbit number')
        return k,i,g
    s,*A=a.splitlines();t,*B=b.splitlines()
    for src,primal in ((A,False),(B,True)):
        for line in src:
            v,*r=line.split()
            v=int(v)
            if r==['CAP']:
                need(not cap and not primal,'chart cap')
                cap=v
                continue
            k,i,g=entry(r)
            if len(r)==6:
                j=entry(r[3:])
                need(not primal and i==j[1]==-2 and (k,i,g)<j,'common row adjustment')
                put(common,((k,i,g),j),v)
                continue
            need(len(r)==3,'row')
            for y,f,z in orbit(k,i,g):
                if primal:
                    need(i==-2 and v>0,'mass')
                    put(mu,(y,z),v)
                elif i==-1:
                    need(len(z)==1,'row value')
                    put(w,(y,z[0]),v)
                else:
                    need(0<=i<4 and v>0,'bad potential')
                    put(pot,(y,f,z),v)
    return int(s),int(t),w,pot,common,mu,cap

def portions(i,g):
    starts=tuple(x for x in g if x[i])
    ends=tuple(x[:i]+(x[i]+1,)+x[i+1:]for x in g if x[i]<2)
    return starts,ends

def match(A,B):
    """Bipartite injection from moved large portions into target portions."""
    X=list(A.elements());Y=list(B.elements())
    opts={u:[j for j,v in enumerate(Y)if set(u)<=set(v)]for u in set(X)}
    match={}
    def aug(i,seen):
        for j in opts[X[i]]:
            if j in seen:continue
            seen.add(j)
            if j not in match or aug(match[j],seen):
                match[j]=i
                return True
        return False
    for i in range(len(X)):need(aug(i,set()),'impossible merge')
    need(set(match.values())==set(range(len(X))) and
         all(set(X[i])<=set(Y[j])for j,i in match.items()),'bad injection')
    return len(match)

def check(h):
    C=graphs(h)
    s,t,w,pot,common,mu,cap=read(h)
    allowed={(k,i,g)for k in C for g in C[k]if len(g)>1
             for i in range(4)if all(x[i]for x in g)}
    adj={a for k in C for g in C[k]for a,z in adjustments(k,g)}
    need(set(w)<=set(product(C,V)) and s>0 and t>0 and set(pot)<=allowed and
         set(common)<=adj and all(g in C[k]for k,g in mu),'support')
    for k,i,g in allowed:
        need(all(pot[k,i,g]>=pot[k,i,p]for p in combinations(g,2)),'not superadditive')
        j=flip(k,i)
        need(tuple(x[:i]+(x[i]-1,)+x[i+1:]for x in g)in C[j],'not closed under deletion')
    fees=Counter();no_common=0;uniform=0
    bound={k:s-(3 if k in (0,7)else -1)*cap for k in C}
    need(sum(bound.values())==8*s and min(bound.values())>=0,'invalid chart fees')
    for k in C:
        for i in (1,2,3):
            j=flip(k,i)
            for g in C[k]:
                if len(g)<2 or any(x[i]==1 for x in g):continue
                a,b,p=pairkey(k,i,g)
                x,y,q=pairkey(j,i,g)
                need(g in C[j]and (a,b,p)==(x,y,-q),'does not cancel')
    S=defaultdict(Counter);T=defaultdict(Counter)
    rows=Counter();joint=Counter()
    for k in C:
        for g in C[k]:
            v=sum(w[k,x]for x in g)
            extra=sum(z*common[a]for a,z in adjustments(k,g))
            v+=extra
            m=mu[k,g]
            for x in g:rows[k,x]+=m
            for n in (2,3):
                for p in combinations(g,n):joint[k,p]+=m
            for i in range(4):
                u,b=portions(i,g);l=flip(k,i)
                v+=pot[l,i,b]-pot[k,i,u]
                if len(u)>1:S[k,i][u]+=m
                if len(b)>1:T[l,i][b]+=m
            fees[v-bound[k]]+=1
            no_common+=int(v-extra>bound[k]);uniform+=int(v>s)
    need(max(fees)==0,'dual overflow')
    need(all(rows[k,x]==t for k,x in product(C,V)),'bad cover')
    for (k,p),m in list(joint.items()):
        for i in range(1,4):
            if all(x[i]!=1 for x in p):
                need(joint[flip(k,i),p]==m,'changed overlap')
    links=sum(match(S[k,i],T[k,i])for k,i in product(C,range(4)))
    mass=[sum(mu[k,g] for g in C[k])for k in C]
    need(len(set(mass))==1,'unequal total mass')
    price=Fraction(sum(w.values()),8*s)
    need(price==Fraction(sum(mu.values()),8*t)==(Fraction(373,8)if h==3 else 47),'price')
    need((no_common,uniform)==((668,828)if h==3 else (0,822)),'negative controls')
    return dict(without_adjustment=no_common,uniform_cap=uniform,group=h,price=str(price),cliques=sum(map(len,C.values())),potential_terms=len(pot),
        all_projections=len(allowed),adjustments=len(common),scale=s,fees=bound,
        primal_scale=t,matches=links,upper=sum(mu.values()),lower=sum(w.values()),tight=fees[0])
if __name__=='__main__':print(json.dumps([check(g)for g in (3,6)],indent=2))
