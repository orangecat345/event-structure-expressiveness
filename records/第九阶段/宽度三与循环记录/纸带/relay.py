"""Checks for the high-route experiment. Independent of generated three-axis tables."""
from collections import Counter,deque
from itertools import product,permutations,combinations
from pathlib import Path
import json,sys
from math import comb
from incidence import Study,require,shuffles
from probe import HERE,A,PUB
from corner import step,execute,physical,distinct,out
from anchors import SKELETON,ORD
from penultimate import Penultimate
from every import ISOLATED

H=A+(0,2,4,5)
NONE=-1
def tape(n):
    require(n>=1)
    return H*(n-1)+A

def charts():
    # Every relevant point in every possible chart. Check which representative
    # lists may share its code, even when other coordinates differ.
    need=[{0},{43},{45},{49},{42},{35},{34},{33},{19,29},{15},{6},{3}]
    items=[]
    for t in range(12):
        p=execute((0,0),H[:t])
        names=need[t]
        total=0
        for k in range(16):
            rows=[[physical(x,k)for x in h]for h in SKELETON]
            seen={i for i,R in enumerate(rows)if p in R}
            if not seen:continue
            total+=1
            compat={i for i,R in enumerate(rows)if all(not distinct(p,x)for x in R)}
            require(seen==names==compat,'unprotected',p,k,seen,compat)
            if t in (7,8):require(all(rows[i][0]==p for i in names))
        require(total>0 and bool(names&ISOLATED)==(t not in (5,6,7,8,9)))
        items.append((p,sorted(names),total))
    require(execute((0,0),H)==(0,0))
    matches=[]
    for k in range(16):
        P=[physical(x,k)for x in SKELETON[33]]
        if P[0]!=(0,61)or step(P[1],3)is None:continue
        T=[physical(x,k^2)for x in SKELETON[29]]
        L=[physical(x,k^2)for x in SKELETON[19]]
        require(T[0]==L[0]==(0,53)and T==[step(p,3)for p in P])
        require(distinct(L[1],T[1]))
        matches.append((k,P[1][1],T[1][1],L[1][1]))
    require(len(matches)==4)
    for k,_,u,_ in matches:
        for j,_,_,v in matches:require(distinct((0,u),(0,v)))
    return dict(points=items,common=matches)

def token(z,old,i):
    """z gives the local phases before the next action at tape i."""
    now=z[i]%12
    if now==6:
        if old<0 and all(j==i or a%12 in (7,8)for j,a in enumerate(z)):return i
    if now==8 and old>=0 and (old==i or z[old]%12==7):return NONE
    return old
def active(z):
    return all(v%12 in (7,8)for v in z)

def witness_pairs(r):
    pairs=set()
    for i,j in combinations(range(len(r)),2):
        for m,n in product(range(r[i]),range(r[j])):
            a,b=12*m,12*n
            pairs.add((i,a+7,j,b+7))
            if m+1<r[i]:pairs.add((i,a+9,j,b+8))
            if n+1<r[j]:pairs.add((i,a+8,j,b+9))
    require(len(pairs)==sum(3*a*b-a-b for a,b in combinations(r,2)))
    return pairs

def specific(r,p):
    """A single adjacent swap for EACH of the claimed positions."""
    i,t,j,u=p
    if t%12==9:i,t,j,u=j,u,i,t
    prefix=[]
    tail=[]
    count=[0]*len(r)
    def go(k,n,where):
        require(count[k]<=n<=len(tape(r[k])))
        where.extend([k]*(n-count[k]))
        count[k]=n
    go(i,t-7 if t%12==7 else t-8,prefix)
    go(j,u-7 if u%12==7 else u-9,prefix)
    go(i,count[i]+4,prefix)
    go(j,count[j]+4,prefix)
    for k in range(len(r)):
        if k not in (i,j):go(k,len(tape(r[k])),prefix)
    if t%12==7:
        go(i,t-1,prefix);go(j,u-1,prefix)
        count[i]=t;count[j]=u
        go(i,t+1,tail);go(j,u+1,tail)
    else:
        go(j,u-1,prefix);go(i,t-1,prefix)
        count[i]=t;count[j]=u
        go(j,u+11,tail)
    go(i,len(tape(r[i])),tail);go(j,len(tape(r[j])),tail)
    return tuple(prefix),(i,j),tuple(tail)

def physical_machine(r,masks=None):
    q=len(r)
    ts=tuple(tape(a)for a in r)
    m=Penultimate(masks or (0,)*q)
    s=Study(ts,m.start,m.step)
    coord={(s.zero,m.start):NONE}
    photos=[execute((0,0),H[:t])for t in range(12)]
    storage={}
    for z,c in sorted(s.graph):
        old=coord[z,c]
        require(old<0 or z[old]%12 in (7,8))
        require(not active(z) or old>=0)
        require(storage.setdefault((tuple(k%12 for k in z),old),c)==c)
        phys=[photos[k%12] for k in z]
        require(m.supports(c,phys) and list(m.read(c))==[(*out(p),p[0]&mask)for p,mask in zip(phys,m.masks)])
        for i,next_state in s.graph[z,c].items():
            new=token(z,old,i)
            require(coord.setdefault(next_state,new)==new,'two incompatible markers')
    require(len(s.finals)==q and {coord[s.n,c]for c in s.finals}==set(range(q)))
    groups=witness_pairs(r)
    require(groups==s.pivots.keys() and groups==s.corners.keys())
    for p in groups:
        left,(i,j),right=specific(r,p)
        require(s.trace(left)[0][i]+1==(p[1]if i==p[0]else p[3]))
        require(s.trace(left)[0][j]+1==(p[3]if i==p[0]else p[1]))
        x=s.trace(left+(i,j)+right);y=s.trace(left+(j,i)+right)
        require(x[0]==y[0]==s.n and x[1]!=y[1])
        s.witness(p)
    return dict(rounds=r,masks=m.masks,pairs=len(groups),vertices=len(s.graph),arcs=sum(map(len,s.graph.values())),
                finals=sorted(s.finals.items()),paths=shuffles(s.n))

def all_rounds(q,masks=None):
    """Exact finite closure of the phase-mark-code graph, including returns to zero."""
    m=Penultimate(masks or tuple((3*i+7)%8 for i in range(q)))
    root=(0,)*q,NONE
    seen={root:m.start}
    inverse={(root[0],m.start):NONE}
    todo=deque([root])
    edges=0
    finals=set()
    while todo:
        z,d=key=todo.popleft()
        c=seen[key]
        if z==(8,)*q:
            require(d>=0)
            finals.add(c)
        for i in range(q):
            e=token(z,d,i)
            y=z[:i]+((z[i]+1)%12,)+z[i+1:]
            b=m.step(c,i,H[z[i]])
            k=y,e
            if k not in seen:
                seen[k]=b;todo.append(k)
            require(seen[k]==b and inverse.setdefault((y,b),e)==e,'phase relation')
            edges+=1
    require(len(finals)==q)
    return dict(masks=m.masks,vertices=len(seen),arcs=edges,finals=sorted(finals))

def abstract_step(z,owner,i):
    """0 outside, 1 at P, 2 at T. No other vertex is retained here."""
    w=z[:i]+((z[i]+1)%3,)+z[i+1:]
    if z[i]==0 and owner<0 and all(w):owner=i
    if z[i]==2 and owner>=0 and (i==owner or z[owner]==1):owner=NONE
    return w,owner

def local_swaps(q):
    t=(0,)*q,NONE
    todo=deque([t]);seen={t};diff=Counter();same=Counter()
    while todo:
        key=todo.popleft()
        z,owner=key
        for i in range(q):
            nxt=abstract_step(z,owner,i)
            if nxt not in seen:seen.add(nxt);todo.append(nxt)
            for j in range(i):
                a=abstract_step(*nxt,j)
                b=abstract_step(*abstract_step(z,owner,j),i)
                (diff if a!=b else same)[z[i],z[j]]+=1
    require(set(diff)=={(0,0),(1,2),(2,1)})
    return dict(arity=q,states=len(seen),inert=sum(same.values()),changed=sorted(diff.items()))

def stage(path):
    """One controlled chain of openings and closings."""
    a=lambda i:[i]*8
    b=lambda i:[i]*4
    run=a(path[0])
    for i,j in zip(path,path[1:]):run.extend(a(j)+b(i))
    return run+b(path[-1])

def arrange(q,r,orders,miss=None):
    """Returns a complete order. miss=(stage, link) omits just one overlap."""
    s=0
    t=1
    data=[i for i in list(range(1,q))+[0]for _ in A]
    for h,perm in enumerate(orders):
        u=(s,)+perm+(t,)
        w=stage(u)
        if miss and h==miss[0]:
            a=8+12*miss[1]
            w=w[:a]+w[a+8:a+12]+w[a:a+8]+w[a+12:]
        data.extend(w)
        if h<len(orders)-1:
            data.extend(i for i in range(q)if i!=t for _ in range(8))
            data.extend(i for i in range(q)if i!=t for _ in range(4))
        s,t=t,s
    count=Counter(data)
    for i in range(q):
        v=12*r-4-count[i]
        require(v%12==0 and v>=0)
        data.extend([i]*v)
    return tuple(data)

def result(order,m):
    z=[0]*m.q;c=m.start;old=NONE
    for i in order:
        c=m.step(c,i,H[z[i]%12])
        old=token(z,old,i)
        z[i]+=1
    g,h=m.decode(c)
    require(len(set(z))==1 and z[0]%12==8)
    require(h==-1 and g==[19 if i==old else 29 for i in range(m.q)])
    return old
def linear(q,r,m):
    run=tuple(range(1,q))+(0,)
    order=tuple(i for i in run for _ in range(8))+tuple(i for i in range(q)for _ in range(12))*(r-1)
    require(result(order,m)==0)
    for j in range(1,q):
        i=8*(j-1)+4
        w=order[:i]+order[i+4:8*q]+order[i:i+4]+order[8*q:]
        require(result(w,m)==j)
        for k in range(r-1):
            left=8*q+12*q*k+8
            right=8*q+12*q*k+12*j
            w=order[:left]+order[right:right+8]+order[left:right]+order[right+8:]
            require(result(w,m)==j)
    return r*(q-1)
def factor(q,r):
    m=Penultimate(tuple(i%8 for i in range(q)))
    k=r//2
    perms=list(permutations(range(2,q-1)))
    base=failed=0
    for orders in product(perms,repeat=k):
        order=arrange(q,r,orders)
        require(result(order,m)==k%2)
        base+=1
        for h in range(k):
            for i in range(q-3):
                other=arrange(q,r,orders,(h,i))
                who=result(other,m)
                require(who!=k%2 and (h==k-1 or who==q-1))
                failed+=1
    return dict(q=q,r=r,factorial_base=base,adjacent_stage=failed,linear=linear(q,r,m))

def run():
    return dict(contacts=charts(),closure=[all_rounds(q)for q in (2,3,4)],
                concrete=[physical_machine(r)for r in ((1,1),(1,2),(1,4),(2,3),(3,3),(2,5),(10,10),(1,2,3),(2,2,2),(3,3,3))],
                lamps=[physical_machine((2,2),(j,7-j))for j in range(8)],
                local=[local_swaps(q)for q in range(2,8)],
                decisions=[factor(q,r)for q,r in ((5,2),(5,6),(6,4),(7,3),(8,2))])
if __name__=='__main__':
    print(json.dumps(run(),indent=1))
