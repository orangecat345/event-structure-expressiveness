"""Nonuniform tapes. Comparison cost counts queries only, not local simulation.

An action is (axis, ordinal). Ordinals 0,1,2 are the first a,b,e;
the physical H-tape positions are 7,8,9 and later by periods of twelve.
"""
from collections import Counter
from itertools import combinations,permutations,product
from math import comb, factorial,prod
from random import Random
from incidence import require
from relay import H, token, Penultimate,abstract_step,NONE
from decide import Tree, projections
def ceil_log(k):return (k-1).bit_length()
def lengths(r):return tuple(3*n-1 for n in r)
def labels(w,q):
    t=[0]*q
    for i in w:
        yield i,t[i]
        t[i]+=1
def physical(p):
    i,t=p
    return i,7+12*(t//3)+t%3
def owner(seq,q):
    a=((0,)*q,NONE)
    for i in seq:a=abstract_step(*a,i)
    require(a[0]==(2,)*q and a[1]>=0,'incomplete')
    return a[1]
def check_physical(seq,r,m,expected):
    cs=m.start;z=[0]*m.q
    mark=-1
    for i in seq:
        cs=m.step(cs,i,H[z[i]%12]);mark=token(z,mark,i);z[i]+=1
    require(z==[12*n-4 for n in r]and mark==expected)
    g,h=m.decode(cs)
    require(h==-1 and g==[19 if i==mark else 29 for i in range(m.q)])
def presorted(r):
    require(len(r)>=2 and min(r)>0 and list(r)==sorted(r,reverse=True))
def classify(r,before):
    """Adaptive upper bound; the oracle accepts two distinct physical positions."""
    presorted(r)
    s=lengths(r)
    one=[i for i,n in enumerate(r)if n==1 and i!=0]
    def ask(x,y):
        require(x[0]!=y[0])
        return before(physical(x),physical(y))
    if one:
        last=one[0]
        for j in one[1:]:
            if ask((last,0),(j,0)):last=j
        if r[1]==1:
            low=0;hi=r[0]-1
            while low<hi:
                mid=(low+hi)//2
                if ask((last,1),(0,3*mid+2)):hi=mid
                else:low=mid+1
            return last if ask((0,3*low),(last,0))else 0
    def chain(i):return [(i,j)for j in range(s[i])]
    def merge(l,u):
        a=[];v=w=0
        while v<len(l)and w<len(u):
            if ask(l[v],u[w]):a.append(l[v]);v+=1
            else:a.append(u[w]);w+=1
        return a+l[v:]+u[w:]
    def fold(branch):
        if not branch:return []
        if len(branch)==1:return chain(next(iter(branch.values())))
        require(''not in branch)
        return merge(*(fold({c[1:]:i for c,i in branch.items()if c[0]==k})for k in '01'))
    def digit(i):
        w=bin(i)[2:]
        return '0'*(len(w)-1)+w
    short=fold({digit(i+1):i for i,n in enumerate(r)if i and n>1})
    if one:short=merge(short,chain(last))
    long=chain(0)
    # Exponential search followed by bisection.
    z=0;out=[]
    for x in short:
        gap=1;low=z
        while z+gap<=len(long)and ask(long[z+gap-1],x):
            low=z+gap;gap*=2
        hi=min(len(long),z+gap-1)
        while low<hi:
            mid=(low+hi)//2
            if ask(long[mid],x):low=mid+1
            else:hi=mid
        out.extend(long[z:low]);out.append(x)
        z=low
    out.extend(long[z:])
    reduced=sorted(set(i for i,t in out))
    require(len(reduced)==len(r)-len(one)+int(bool(one)))
    return reduced[owner((reduced.index(i) for i,t in out),len(reduced))]
def solve(r,seq):
    q=len(r)
    at={physical(p):j for j,p in enumerate(labels(seq,q))}
    visits=[]
    def before(x,y):
        visits.append((x,y))
        return at[x]<at[y]
    answer=classify(r,before)
    require(answer==owner(seq,q),r,seq,answer,visits)
    if r[1]==1:require(len(visits)<=q-1+ceil_log(r[0]))
    return len(visits)
def one(r):
    # All distinct cuts of the last singleton among a long tape.
    presorted(r)
    q=len(r)
    cut=[t for t in range(3*r[0]-1)if t%3!=1]
    bits=[];depth=0
    prefix=[i for i in range(1,q-1)for _ in range(2)]
    for t in [-1]+cut:
        word=prefix+[0]*(t+1)+[q-1]*2+[0]*(3*r[0]-2-t)
        bits.append(owner(word,q))
        depth=max(depth,solve(r,word))
    require(bits==[0,q-1]*r[0]and depth==q-1+ceil_log(r[0]))
    return dict(rounds=r,cuts=len(bits),depth=depth)
def stats(m):
    L=m[0];T=sum(m);B=T-L
    count=factorial(T)//prod(factorial(a)for a in m)
    slots=comb(T,B)
    k=[sum(v>=t for v in m)for t in range(1,L+1,2)]
    layers=prod(factorial(u-3)for u in k if u>=5)
    ranks=prod(i**a for i,a in enumerate(m,1))
    require(ranks<=count<=slots*ranks*ranks)
    require(ranks<=slots**5*layers**6)
    require(T+1<=len(m)*(L+1))
    return dict(interleavings=count,slots=slots,layers=layers,ranks=ranks)
def mixed(m):
    """All insertions of individual first-person moves into a fixed tail."""
    r=tuple(n+1 for n in m);q=len(r)
    start=tuple(i for i in (*range(1,q),0)for _ in range(2))
    t=sum(m)
    tail=[i for i in range(1,q)for _ in range(m[i])]
    main=Penultimate((0,)*q)
    def repeat(x,n):return tuple(i for i in x for _ in range(n))
    def physical(x):return tuple(i for i in (*range(1,q),0)for _ in range(8))+repeat(x,12)
    def actual(x):return start+repeat(x,3)
    tested=0
    for places in combinations(range(t),m[0]):
        it=iter(tail)
        x=tuple(0 if i in places else next(it)for i in range(t))
        check_physical(physical(x),r,main,0)
        require(owner(actual(x),q)==0)
        solve(r,actual(x))
        # Each such boundary covers any other insertion first differing here.
        for u in range(t):
            if x[u]!=0:continue
            v=next((k for k in range(u+1,t)if x[k]!=0),t)
            if v==t:continue
            j=x[v]
            head=x[:u];rest=x[u+1:v]+x[v+1:]
            new=physical(head)+(0,)*8+(j,)*8+(0,)*4+(j,)*4+repeat(rest,12)
            check_physical(new,r,main,j)
            new=actual(head)+(0,j,0,0,j,j)+repeat(rest,3)
            require(owner(new,q)==j)
            solve(r,new)
            tested+=1
    return dict(extra=m,base=comb(t,m[0]),changed=tested)
def stages(m):
    r=tuple(n+1 for n in m);q=len(r)
    ks=[sum(v>=t for v in m)for t in range(1,m[0]+1,2)]
    ks=[k for k in ks if k>=5]
    main=Penultimate(tuple(i%8 for i in range(q)))
    def path(orders,miss=None):
        a=[i for i in (*range(1,q),0)for _ in range(8)]
        x=0;y=1
        for h,P in enumerate(orders):
            u=(x,)+P+(y,)
            a.extend([x]*8)
            for j,(s,z)in enumerate(zip(u,u[1:])):
                w=[s]*4
                v=[z]*8
                a.extend(w+v if miss==(h,j)else v+w)
            a.extend([y]*4)
            if h+1<len(orders):
                v=[i for i in range(ks[h+1])if i!=y and i!=2]+[2]
                for n in (8,4):a.extend(i for i in v for _ in range(n))
            x,y=y,x
        count=Counter(a)
        for i in range(q):
            n=m[i]*12+8-count[i];require(n%12==0 and n>=0)
            a.extend([i]*n)
        return tuple(a)
    total=fail=vanish=0
    for orders in product(*(permutations(range(3,k))for k in ks)):
        p=path(orders);total+=1
        check_physical(p,r,main,len(orders)%2)
        for h,k in enumerate(ks):
            for j in range(k-3):
                who=((h%2,)+orders[h])[j]
                if h+1<len(ks):
                    if who>=ks[h+1]:vanish+=1
                    else:who=2
                qword=path(orders,(h,j))
                check_physical(qword,r,main,who)
                require(who!=len(orders)%2)
                fail+=1
    require(total==stats(m)['layers'])
    return dict(extra=m,count=total,changed=fail,retired=vanish)
def small(r):
    q=len(r)
    n=lengths(r)
    best=0
    def test(seq):
        nonlocal best
        best=max(best,solve(r,seq))
        return owner(seq,q)
    tests,data=projections(n,test)
    t=Tree(tests,data)
    expected=sum(3*x*y-x-y for x,y in combinations(r,2))
    require(len(t.gates)==expected)
    D=t.depth()
    require(q-1+ceil_log(r[0])<=D<=best)
    if r[1]==1:require(D==best)
    return dict(rounds=r,histories=len(data),fixed=expected,exact=D,algorithm=best)
def run():
    seed=Random(2211)
    k=0
    for q in range(2,13):
        for i in range(100):
            r=tuple(sorted([seed.randint(1,max(1,12-i%13))for _ in range(q)],reverse=True))
            w=[i for i,n in enumerate(lengths(r))for _ in range(n)]
            seed.shuffle(w);solve(r,w);stats(tuple(n-1 for n in r));k+=1
    # One million rounds, logarithmic calls, no explicit list.
    calls=[]
    def demand(earlier,later):
        calls.append((earlier,later))
        return earlier[0]==1
    require(classify((10**6,1),demand)==0 and len(calls)==21)
    return dict(random_counts=k,deep=len(calls),single=[one((r,)+(1,)*(q-1))for q in (2,3,5,7)for r in (1,2,3,4,7,11,21)],
        insertions=[mixed(m)for m in [(5,3),(4,2,1),(4,1,1,0),(2,2,2,1,1)]],
        unequal=[stages(m)for m in [(4,4,3,3,3,1),(5,5,5,5,5,3,1),(4,4,4,3,3,2,1)]],
        exact=[small(r)for r in ((1,1),(2,1),(2,2),(3,1),(3,2),(4,1),(2,1,1),(3,1,1),(1,1,1,1))])
if __name__=='__main__':print(run()['exact'])
