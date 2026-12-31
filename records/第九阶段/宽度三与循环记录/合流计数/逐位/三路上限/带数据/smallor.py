"""Residual graphs with intersecting triple supports."""
from itertools import combinations, permutations
from math import prod
def cubic(m,h,raw=False):
    # private ports first chosen in sorted multiplicity order
    def visit(z,a):
        if len(a)==m:
            if not z:yield a
            return
        for i in range(min(2,z,a[-1]if a else 2),-1,-1):yield from visit(z-i,a+[i])
    q=set()
    for atoms in visit(h,[]):
        b=[3-v for v in atoms]
        edges=list(combinations(range(m),2))
        perms=[]if raw else [p for p in permutations(range(m))if all(atoms[x]==atoms[y]for x,y in enumerate(p))]
        rank={e:i for i,e in enumerate(edges)}
        coords=[[rank[tuple(sorted((p[x],p[y])))]for x,y in edges]for p in perms]
        def fill(k,row):
            if k==len(edges):
                if any(b):return
                shape=tuple(row)
                if shape in q:return
                q.update(tuple(row[j] for j in w)for w in coords)
                msk=[];count=0
                for priv in atoms:
                    msk.append(((1<<priv)-1)<<count);count+=priv
                for (i,j),c in zip(edges,row):
                    v=((1<<c)-1)<<count
                    msk[i]|=v;msk[j]|=v;count+=c
                yield count,msk
                return
            i,j=edges[k]
            if j==i+1 and any(b[:i]):return
            for t in range(min(b[i],b[j],2)+1):
                b[i]-=t;b[j]-=t
                yield from fill(k+1,row+[t])
                b[i]+=t;b[j]+=t
        yield from fill(0,[])
def best(n,H):
    N=1<<n;v=[]
    for x in range(N):
        u=0
        for a in H:
            if a&x==a:u|=a
        v.append(x^u)
    opts=[]
    for y in range(N):
        if not any(y&a==0 for a in H):opts.append((sum(u&y==0 for u in v),y))
    return max(opts)
def perfect(H):
    if not H:return True
    return any(perfect(H[1:j]+H[j+1:])for j in range(1,len(H))if H[0]&H[j])
def test():
    for m,h in ((3,1),(6,2),(2,0),(5,1),(4,0)):
        t=sorted((best(n,H),n,H)for n,H in cubic(m,h))
        print(m,h,len(t),t[:4],flush=True)
if __name__=='__main__':test()

from fractions import Fraction as Q
def need(v,*reason):
    if not v:raise ValueError(*reason)
limit=Q(18**6,5**10)
def census():
    # Preserve exact powers. In the graph of triple supports, s single-edge
    # stars, l two-edge stars, h private positions, t tight pairs.
    S=Q(11,10)**6;L=Q(128,125)**3;H=Q(8,5);T=Q(17,16)**6
    TRI=Q(47**6,5**14)
    need(TRI*H**2>=limit and H**3>=limit and S**3>=limit and L**18>=limit)
    kept=[]
    for s in range(3):
        for h in range(3):
            for l in range(18):
                r=s+l;m=2*r+l
                if (l+h)%2 or not m or 9*l>8*r+3*h:continue
                for t in range(l+1):
                    if 3*l>2*r+t+h or 2*t>4*r-3*l+h:continue
                    z=S**s*L**l*H**h*T**t
                    if z<limit:kept.append([s,l,h,t,m,str(z)])
    cases=sorted({(m,h)for s,l,h,t,m,z in kept})
    need(cases==[(2,0),(3,1),(4,0),(5,1),(6,2),(8,0)],cases)
    scan=[]
    for m,h in cases:
        n=(3*m+h)//2
        if m==8:
            count=0
            for j,H0 in cubic(m,h,True):
                need(j==n and perfect(H0))
                count+=1
            need(count==170555 and S**4>=limit)
            scan.append([m,h,count,'perfect'])
        else:
            a=[]
            for j,H0 in cubic(m,h):
                need(n==j)
                v,b=best(n,H0)
                if (m,h)==(3,1):need(v==17)
                else:need(Q(v**6,5**(2*n))>=limit)
                a.append([H0,v,b])
            scan.append([m,h,len(a),a])
    need(Q(17**6,5**10)*Q(3**6,5**4)**3>=limit)
    return dict(cutoff=str(limit),kept=kept,scan=scan)
