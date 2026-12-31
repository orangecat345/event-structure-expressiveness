from prism import *
from functools import lru_cache

@lru_cache(None)
def weakmask(a,b,c):
    # do not allow a missing pair even in projection if every available
    # triple of codes would include an incompatible strong witness.
    out=0
    for pattern in SIG[a,b,c]:
        for x,y,z in pattern:
            for l,r in CORNERS:
                if x in (-1,l) and y in (-1,r):
                    out |= bit(l,r)
    return out
@lru_cache(None)
def avail(a,b,c,d,e):
    return weakmask(a,b,c)&weakmask(a,d,e)

@lru_cache(None)
def adjusted(p,t):
    total=0;d=[0]*10
    for h,k in product(range(10),repeat=2):
        strong=weak=0
        for x,s,i in B[h]:
            for y,b,j in B[k]:
                idx=2*x+y
                tag=bit(s,b)
                if not p[idx]&tag:
                    if not t[idx]&tag:weak|=bit(i,j)
                    else:strong|=bit(i,j)
        if not strong|weak:continue
        total+=cell(h>=4,k>=4,strong,weak)
        d[h]+=(k>=4)
    return total,tuple(d)
def axes(xy,xz,yz):
    for u,v,w in ((xy,xz,yz),(xz,xy,transpose(yz)),(yz,transpose(xy),transpose(xz))):
        yield (u,tuple(avail(u[2*i+j],v[i*2],w[j*2],v[i*2+1],w[j*2+1]) for i,j in CORNERS))
def bound(t):
    (a,d),(b,e),(c,f)=t
    ax,ai=adjusted(a,d);bx,bi=adjusted(b,e);cx,cj=adjusted(c,f)
    _,aj=adjusted(transpose(a),transpose(d));_,bk=adjusted(transpose(b),transpose(e));_,ck=adjusted(transpose(c),transpose(f))
    fs=sum(min(50,f) for f in (ax,bx,cx))
    ds=sum(map(sum,(ai,aj,bi,bk,cj,ck)))
    return (180*fs+40*ds,fs,ds)
def run(verbose=False):
    rows=candidates()
    seen=Counter();witness={};skips=0;tot=0;minf=mind=10**9
    coarse={p:(min(50,cost(p)[0]),cost(p)[1]) for p in rows}
    for t in prism(rows):
        tot+=1
        a,b,c=map(coarse.__getitem__,t)
        f=a[0]+b[0]+c[0];d=a[1]+b[1]+c[1]
        # Upgrading a strong prohibition to a projected prohibition can only
        # increase the fee. The number d only uses the strong prohibition.
        mind=min(mind,d)
        if f>93:
            skips+=1
            continue
        r=tuple(axes(*t))
        n=bound(r)
        demand(n[2]==d and n[1]>=f,'invalid pruning bound')
        minf=min(minf,n[1]);seen[n]+=1
        witness.setdefault(n,r)
    if verbose:
        for a in sorted(seen)[:14]:print(a,seen[a],witness[a])
    demand((tot,minf,mind)==(2128552,90,78) and min(seen)[0]==19320 and seen[min(seen)]==8,'triple bound')
    return dict(matrices=len(rows),rows=sum(map(len,rows.values())),pairs=sum(len(v)**2 for v in rows.values()),
                count=tot,minimum=min(seen)[0],minimizers=seen[min(seen)],leastCap=minf,leastD=mind,
                examined=sum(seen.values()),skips=skips,lower=125000+min(seen)[0]//6)
if __name__=='__main__': print(run(True))
