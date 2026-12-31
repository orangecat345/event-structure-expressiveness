"""Three-way compatibility at a single reduced block triple, experimental."""
from strength import *
AX=((0,1,2),(0,2,1),(1,2,0))
CUBE=list(product((0,1),repeat=3))
PROJ=lambda u,i,j:2*u[i]+u[j]
def sub(z,n=8):return [i for i in range(n) if z>>i&1]
@lru_cache(None)
def lift(mask,k,u):
    i,j=[i for i in range(3)if i!=k]
    return sum(1<<a for a,p in enumerate(CUBE) if p[k]==u and (mask>>PROJ(p,i,j))&1)
@lru_cache(None)
def layers(m,i,j,k):
    return [sum(1<<l for l in {PROJ(CUBE[a],i,j)for a in sub(m)if CUBE[a][k]==u}) for u in (0,1)]
def test(mask,star,weak):
    for i in sub(mask,4):
        if not (1<<i)&star:continue
        if mask>>(i^1)&mask>>(i^2)&1:return False
        if (1<<i)&weak and mask>>(i^3)&1:return False
    return True
def forbidden(S,W,a,b):
    r=q=s=0
    for x,i,k in B[a]:
        for y,j,l in B[b]:
            u=2*x+y;z=bit(i,j)
            if not S[u]&z:
                r|=bit(k,l)
                if not W[u]&z:q|=bit(k,l)
                if S[u]in SATS:s|=bit(k,l)
    return r,q,s
@lru_cache(None)
def ideals(a,b,f,w):
    req=[10,12]+[3]*a+[5]*b
    options=[k for k in range(1,16)if test(k,f,w)]
    ans=set()
    def rec(rest,assign):
        if rest:
            x=rest[0]
            rec(rest[1:],assign+[x])
            for i,y in enumerate(assign):
                if x|y in options:rec(rest[1:],assign[:i]+[x|y]+assign[i+1:])
        else:ans.add(tuple(sorted(assign)))
    rec(req,[])
    l=min(map(len,ans))
    return [z for z in sorted(ans)if len(z)==l]
@lru_cache(None)
def tight(a,b):
    return tuple(product(*[B[i] for i in (a,b)]))
def efficient(T,Q):
    F=[forbidden(s,w,Q[i],Q[j])for (s,w),(i,j,k) in zip(T,AX)]
    O=[ideals(Q[i]>=4,Q[j]>=4,r,q)for (i,j,k),(r,q,s)in zip(AX,F)]
    return F,O
def safe(T,Q,F,m):
    for (r,q,s),(i,j,k) in zip(F,AX):
        a,b=layers(m,i,j,k)
        if not test(a,r,q) or not test(b,r,q):return False
        if not test(a|b,s,s):return False
    # For any route triple, if the centre is covered, its directional
    # projections must extend one of the true triple's allowable rows.
    (a,_),(b,_),(c,_)=T
    for (x,r,i),(y,s,j),(z,t,k) in product(*[B[i]for i in Q]):
        if not (m>>(4*i+2*j+k)&1):continue
        e=(r,s,t)
        if not any(all(v in (-1,e[d])or all(CUBE[h][d]==(i,j,k)[d] for h in sub(m))for d,v in enumerate(row))
                for shape in SIG[a[2*x+y],b[2*x+z],c[2*y+z]]for row in shape):return False
    return True
def probes(Q,p,O):
    todo=set()
    for (i,j,k),w in zip(AX,O):
        for m in w:
            if m>>PROJ(p,i,j)&1:todo.add(lift(m,k,p[k]))
    # all full local single-axis lines are mandatory, including central T.
    for u in range(3):
        todo.add(sum(1<<i for i,v in enumerate(CUBE)if all(p[j]==v[j]for j in range(3)if j!=u)))
    return sorted(m for m in todo if not any(n!=m and n&m==m for n in todo))
def cover(T,Q,F,req):
    groups=[]
    for z in req:
        if not safe(T,Q,F,z):return False
    @lru_cache(None)
    def rec(k,fam):
        if k==len(req):return True
        z=req[k]
        for i,m in enumerate(fam):
            if safe(T,Q,F,m|z) and rec(k+1,tuple(sorted(fam[:i]+(m|z,)+fam[i+1:]))):return True
        return len(fam)<3 and rec(k+1,tuple(sorted(fam+(z,))))
    return rec(0,())
def defects(T,Q):
    F,O=efficient(T,Q)
    bad=[]
    for U in product(*O):
        for p in CUBE:
            req=probes(Q,p,U)
            if not cover(T,Q,F,req):
                bad.append((p,req))
                break
        else:return []
    return bad
SAMPLE=((7,11,6,14),(7,6,13,14),(7,11,6,14))
if __name__=='__main__':
    T=tuple(axes(*SAMPLE))
    hist=Counter()
    for Q in product((0,1,2,3,4,6,8,9),repeat=3):
        bad=defects(T,Q)
        if bad:
            k=''.join(sorted(map(rowtype,Q)))
            hist[k]+=1
            if hist[k]<=1:print(Q,efficient(T,Q),bad)
    print(hist)
