"""Simultaneous vertical and horizontal charges in three copies."""
from strength import *
from onefork import enumerate_one, feature

@lru_cache(None)
def crossed(p,t):
    conflicts=[];add=[];L=0
    for i in range(10):
        bad=0;zero=0
        for j in range(10):
            strong=weak=0
            for x,s,k in B[i]:
                for y,l,r in B[j]:
                    if not p[2*x+y]&bit(s,l):
                        if not t[2*x+y]&bit(s,l):weak|=bit(k,r)
                        else:strong|=bit(k,r)
            f=cell(i>=4,j>=4,strong,weak)
            L+=f
            if not f:zero|=1<<j
            if (strong|weak) and j>=4:bad|=1<<j
        conflicts.append(bad);add.append(zero)
    return L,tuple(conflicts),tuple(add)

def additional(a,b,c):
    return sum((b[i]|c[j]).bit_count() for i,j in product(range(10),repeat=2) if a[i]>>j&1)
def detailed(t):
    (p,q),(u,v),(w,x)=t
    A,B0,c=crossed(p,q);D,E,f=crossed(u,v);G,H,i=crossed(w,x)
    _,B1,_=crossed(transpose(p),transpose(q))
    _,E1,_=crossed(transpose(u),transpose(v))
    _,H1,_=crossed(transpose(w),transpose(x))
    F=A+D+G;S=sum(min(a,50)for a in (A,D,G))
    extra=additional(c,E,H)+additional(f,B0,H1)+additional(i,B1,E1)
    return 111*F+19*S+extra,F,S,extra

def standard():
    pool=candidates()
    coarse={p:111*cost(p)[0]+19*min(50,cost(p)[0])for p in pool}
    hist=Counter();seen=0;skips=0
    for t in prism(pool):
        seen+=1
        n=sum(map(coarse.__getitem__,t))
        if n>13000:
            skips+=1
            continue
        val=detailed(tuple(axes(*t)))
        demand(val[0]>=n,'pruning')
        hist[val]+=1
    b=min(hist)
    demand(b[0]<=13000 and seen==2128552,'sample incomplete')
    return dict(seen=seen,skipped=skips,examined=seen-skips,cheapest=b,
                minimizers=hist[b],next=sorted(hist)[1],lower=125000+(b[0]+2)//3)
def special():
    seen=0;hist=Counter()
    for t in enumerate_one():
        seen+=1
        _,_,d,_,_,e,f=feature(*t)
        hist[43*min(50,f)+45*(3*d+2*e)]+=1
    demand(seen==189440 and min(hist)==1713,'single linked vertex')
    return dict(seen=seen,minimum=min(hist),minimizers=hist[min(hist)],lower=127500+min(hist))

if __name__=='__main__':print(standard(),flush=True);print(special())
