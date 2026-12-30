"""Independent audit of charts, cycle lifts, anchoring and the selector bound."""
from itertools import combinations, combinations_with_replacement, product, permutations
from math import prod, factorial
from pathlib import Path
from collections import Counter, deque
from functools import lru_cache
import json, sys

BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE.parent/'循环接口'),str(BASE.parent)]
import cyclic as cy
import packing
import diagonal
from erase import V, key, proj, down, literal
from basis import need

@lru_cache(None)
def axes():
    names,tab=cy.cut_table(cy.FULL)
    U=cy.returns.unions([cy.H[i]for i in cy.split(cy.FULL,0)[0]])
    return names,tab,U

def lifted(period):
    """Only the last B in a round increments the pointer. Check all edges."""
    labels,tab,_=axes()
    need(0<period<=32,'period')
    def counts(v):
        (x,y),n=v
        f=n+int(y!=0)
        return [(f+((x>>i)&1))%period for i in range(3)]+[f%period]+[
            (f-((y>>i)&1))%period for i in range(8)]
    out={};rev={}
    for p,k in product(tab,range(period)):
        c=counts((p,k))
        for a,q in tab[p][2].items():
            d=(k+int(a>=4 and q[1]==0))%period
            z=counts((q,d))
            need(all((m+(a==j))%period==z[j]for j,m in enumerate(c)),'wrong action count')
            out.setdefault((p,k),[]).append((q,d))
            rev.setdefault((q,d),[]).append((p,k))
    for edges in (out,rev):
        start=((0,0),0)
        todo=deque([start]);seen={start}
        while todo:
            for t in edges[todo.popleft()]:
                if t not in seen:todo.append(t);seen.add(t)
        need(len(seen)==len(tab)*period,'unreachable phase')
    return [period,len(seen),sum(map(len,out.values()))]

def anchors():
    _,tab,U=axes()
    need([x for x in tab if tab[x][0]==7]==[(0,0)],'reset output')
    K,O,E=diagonal.obstacle()
    F=set(E)
    need(len(F)==567 and len(K)==11875 and len(O)==166205,'size')
    lower={y for x,y in F};upper={x for x,y in F}
    P=[set(V)-lower,{x for x in V if x[-1]==1 or x not in lower|upper},set(V)-upper]
    need([len(t)for t in P]==[41]*3 and set.union(*P)==set(V),'three anchor sets')
    need(all(not (x in t and y in t)for x,y in F for t in P),'ambiguous anchor')
    cnt=Counter(sum(x in t for t in P)for x in V)
    extra=0;size=0;overlap=0;dels=0
    for i in range(16):
        k=key(i)
        cuts={x:(0,proj(x,k))for x in V}
        need(len(set(cuts.values()))==81,'chart')
        for x,y in combinations(V,2):
            a,b=cuts[x],cuts[y]
            t=packing.words(tab,a,b)
            need(((x,y)in F or (y,x)in F)==(t is None)==packing.formula_pair(U,a,b),'compatibility')
            size+=1
        for x,y in F:
            a,b=literal(x,y,k)
            for j,(p,q)in enumerate(zip(x,y)):
                if p*q:
                    label=2*j+((k[j]-1)^int(p==q==2))
                    kk=k if p==q else k[:j]+(3-k[j],)+k[j+1:]
                    z,t=down(x,j),down(y,j)
                    need((z,t)in F and literal(z,t,kk)==(a^(1<<label),b^(1<<label))
                         and a&(1<<label) and b&(1<<label),'wrong chart edge')
                    need(tab[0,a][2][4+label][1] and tab[0,b][2][4+label][1],'phase change')
                    dels+=1
                    overlap+=int(p!=q)
        for J in range(8):
            extra0=[(x,0)for x in range(1,8)]
            for j,m in enumerate(cy.FREE[:3]):
                if m&J:
                    extra0.extend((m,u<<(2*j))for u in (k[j],3))
            need(len(extra0)==7+2*J.bit_count(),'special count')
            for a,b in list(combinations(extra0,2))+list(product(extra0,cuts.values())):
                need(a in tab and b in tab and packing.words(tab,a,b,0,J) is not None,'extra pair')
                extra+=1
    return dict(chart_pairs=size,anchors=[len(t)for t in P],memberships=dict(cnt),
                edges=len(F),extra_pairs=extra,delete_checks=dels,changed_name=overlap)

def mark(c,r,h):
    # Lower z if necessary. Padded coordinates are completely inert.
    return (c-2*r+h,c+r-h,h,c+4)

def fixed(data):
    # Scan a given priority order. At the first non-inert entry take any label.
    # Every later coordinate must be easy, every earlier one must be inert.
    z=1;ans=0
    for i,(a,u,h,p)in enumerate(data):
        need(0<=a<=u and h>=0,'bad mark')
        ans+=z*h*prod(q[1]for q in data[i+1:])
        z*=a
    return ans+prod(q[1]for q in data)
def avgnum(data):
    return sum(fixed(t)for t in permutations(data))
def form(t):
    def pair(x,y):
        a,b=x[:2];c,d=y[:2]
        return 2*a*c+a*d+b*c+2*b*d
    return 6*prod(v[1]for v in t)+sum(v[2]*pair(*[w for j,w in enumerate(t)if i!=j])
                                        for i,v in enumerate(t))

def accepted(t):
    return all(k!=2 or not any(t[:i])for i,k in enumerate(t))

def selector():
    checked=0
    for n in range(1,6):
        tags=list(filter(accepted,product(range(3),repeat=n)))
        for x,y in product(tags,repeat=2):
            if tuple(map(bool,x))!=tuple(map(bool,y)):continue
            # Distinct entries require a hard endpoint, same mask
            # excludes changes when either coordinate is inert.
            need(sum(2 in p for p in zip(x,y))<=1,'selector collision')
            checked+=1
    return checked

def corners():
    v=[mark(48,r,h)for r in [5,15] for h in (0,r)]
    g=(1,1,0,1)
    w=[g]+v
    count=0
    for t in product(w,repeat=3):
        need(100**3*form(t)>=6*prod(100*z[3]+int(z!=g)for z in t),'scaled gap')
        need(form(t)==avgnum(t),'ordering formula')
        count+=1
    # Projecting onto a full axis and two 48-anchors covers the large-r branch.
    large=[]
    for t in product((48,50,52,54),repeat=3):
        v0=(t[0]+15)*t[1]*t[2]-prod(k+4 for k in t)
        need(v0>0,'large case')
        large.append(v0)
    minima=[]
    for n in range(1,5):
        best,at=min((avgnum(t)//factorial(n)-52**n,t)
                    for t in combinations_with_replacement(v,n))
        need((best>0)==(n<=3),'arity limit')
        minima.append([n,best])
    return dict(vertices=count,large_min=min(large),corner_gap=minima)

def scale(n):
    return (n-1).bit_length()
def price(Js):
    need(1<=len(Js)<=3 and all(type(j)is int and 0<=j<8 for j in Js),'one to three T masks')
    v=[cy.formula(cy.FULL,0,j,True)['price']for j in Js]
    n=prod(v)
    return dict(registered=list(Js),single=v,states=n,bits=scale(n),
                history_upper=prod(x-2 for x in v),factorization='forced at equality')

def audit():
    rel=packing.check_relation(cy.FULL)[1]
    gs=[cy.compare(cy.FULL,0,j)['erased']['test']for j in range(8)]
    need([g['states']for g in gs]==[52,54,54,56,54,56,56,58],'local upper')
    checks=0
    for n in (1,2,3):
        for t in product(range(8),repeat=n):
            need(price(t)['states']==prod(gs[j]['states']for j in t),'target')
            checks+=1
    return dict(graph=rel,anchors=anchors(),phases=[lifted(n)for n in (1,2,3,5,8,13)],
                selectors=selector(),corners=corners(),contracts=checks,upper=gs)

if __name__=='__main__':
    print(json.dumps(price([int(t,0)for t in sys.argv[1:]])if sys.argv[1:]else audit(),indent=2))
