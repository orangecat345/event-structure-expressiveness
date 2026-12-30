"""Optimal W query count in the sparse regime. Unknown rows are D_b=I-L_b.
All answers used by the reconstruction come through a single callback.
The separate simulator below is not part of the reconstruction.
"""
from fractions import Fraction
from collections import Counter
from functools import lru_cache
from math import comb,gcd,lcm
from basis import need,bits,price,Plan
import five, six

def dot(x,y):return (x&y).bit_count()

def dense(n,m):
    # One baseline forces every question of size at most k, together with
    # selected (k+1)-sets. Larger questions cannot substitute for them.
    best=n;total=0;odd=0;even=1
    for j in range(1,min(n,m.bit_length())+1):
        num=comb(n,j);total+=num
        v=even if j%2 else odd
        if m>=v:best=max(best,total+min(m-v,comb(n,j+1)))
        if j%2:odd+=num
        else:even+=num
    return best

def estimate(n,m):
    need(1<=n<=25600 and 1<=m,'parameters')
    k=min(n,m.bit_length())
    base=five.adversary(n,m)
    if m<=5 or n<=4:
        opt=five.exact(n,m)
        return dict(width=k,lower=opt,upper=opt,exact=True)
    if m==6:
        opt=six.target(n)
        return dict(width=k,lower=opt,upper=opt,exact=True)
    base=max(base,dense(n,m))
    # Sparse theorem. Both this and the plain prefix bound hold outside the
    # equality range. The implementation can also use the prefix fallback.
    steps=min(3*m*m,(1<<m)-2*m-2) if m<64 else 3*m*m
    threshold=steps+comb(m,2)
    upper=min(sum(min(m,1<<j)for j in range(n)),max(base,n*(m-1)+steps))
    return dict(width=k,lower=base,upper=upper,exact=base==upper,threshold=threshold)

class Span:
    """Exact orthogonalization of 0/1 tests. Only independent rows make calls."""
    def __init__(self,S):
        self.pts=list(bits(S))
        self.dim=len(self.pts)
        self.rows=[]
        self.known={}
    def rank(self):return len(self.rows)
    def residual(self,w):
        v=[int(bool(w&s))for s in self.pts]
        k=1;y=0
        for u,h,z in self.rows:
            d=sum(x*j for x,j in zip(v,u))
            if d:
                g=gcd(d,h)
                a=h//g;b=d//g
                v=[a*x-b*j for x,j in zip(v,u)]
                k*=a;y=y*a+b*z
                g=gcd(k,y,*v)
                if g>1:v=[t//g for t in v];k//=g;y//=g
        return v,k,y
    def take(self,w,get):
        if w in self.known:return self.known[w]
        v,k,y=self.residual(w)
        if any(v):
            t=get()
            f=k*t-y
            g=gcd(f,*v)
            v=tuple(t0//g for t0 in v)
            self.rows.append((v,sum(x*x for x in v),f//g))
        else:
            need(y%k==0,'nonintegral prediction')
            t=y//k
        self.known[w]=t
        return t
    def projection(self):
        # Orthogonal basis coefficients, clearing denominators once.
        k=lcm(*(q for _,q,_ in self.rows))
        v=[0]*self.dim
        for u,h,z in self.rows:
            c=z*(k//h)
            for i,t in enumerate(u):v[i]+=t*c
        return v,k
    def names(self,allow_line):
        v,k=self.projection()
        def one(f,d):
            if all(t==0 or t==d for t in f):
                return sum(b for b,t in zip(self.pts,f)if t)
        z=one(v,k)
        if z is not None:return [z]
        if allow_line and self.rank()+1==self.dim:
            # The true vector lies on a line. Use one moving coordinate.
            for j,b in enumerate(self.pts):
                u,_,_=self.residual(b)
                if not u[j]:continue
                ans=[]
                for t in [0,k]:
                    f=[m*u[j]+(t-v[j])*z for m,z in zip(v,u)]
                    x=one(f,k*u[j])
                    if x is not None:ans.append(x)
                need(1<=len(ans)<=2,'missing binary point on line')
                return ans
        return []

def linear(P,T,val,ask,pair=False):
    """Determine X on T. A miss means a new independent projection.
    pair=True permits two candidates if one test was deliberately saved.
    """
    H=Span(T)
    H.take(T,lambda:val)
    if val==0:return [0]
    if val==T.bit_count():return [T]
    limit=H.dim-int(pair)
    for i,u in enumerate(P):
        if H.rank()==limit:break
        w=u&T
        a=H.take(w,lambda:ask(i))
        if a==val and w.bit_count()==val:return [w]
    choices=H.names(pair)
    if len(choices)==2 and not any(dot(u,choices[0])!=dot(u,choices[1])for u in P):
        # In this case all rows have been exhausted. The true X is outside the span.
        return []
    return choices

def rook(A,B,P,ask):
    """Y is a singleton in the two-element B. X misses one element in A.
    The dictionary is the list of earlier pairs (a,b) with this shape.
    """
    m=A.bit_count()
    need(m>=3 and B.bit_count()==2,'rook sizes')
    old={(A^u&A,u&B):i for i,u in enumerate(P)if dot(u,A)==m-1 and dot(u,B)==1}
    if not old:return None
    def ask2(entry):return ask(old[entry])-(m-2)
    def known(y,choices):
        for x in choices:
            if (x,y) in old:
                if ask2((x,y))==2:return (A^x)|y
        return None
    x,y=next(iter(old))
    s=ask2((x,y));others=list(bits(A^x))
    if s==2:return (A^x)|y
    if s==0:
        w=B^y
        # With y fixed, one comparison per old label suffices, skipping
        # the last if all remaining labels are represented.
        for i in others[:-1] if all((i,w)in old for i in others) else others:
            if (i,w)in old and ask2((i,w))==2:return (A^i)|w
        return (A^others[-1])|w if all((i,w)in old for i in others) else None
    need(s==1,'rook score')
    z=next((v for v in others if (v,y)in old),0)
    if not z:
        return (A^x)|(B^y) if ask(old[x,y],True)==m-1 else None
    h=ask2((z,y))
    if h==0:return (A^x)|(B^y)
    if h==2:return (A^z)|y
    other=[i for i in others if i!=z]
    if all((i,y)in old for i in other):
        return known(y,other[:-1]) or ((A^other[-1])|y)
    return known(y,other)

def coupled(A,B,Y,U,P,ask):
    """At most b-1 raw readings distinguish a binary A choice and the B label.
    A miss supplies a rank increase, as stated in the proof.
    """
    a,b=A.bit_count(),B.bit_count()
    balanced=(b==4 and Y==2)
    need(len(U)==2 and b>=3 and (Y in (1,b-1) or balanced),'two choices')
    shift=0 if balanced or Y==1 else b-2
    sign=None
    labels={}
    for i,u in enumerate(P):
        d=dot(U[1],u)-dot(U[0],u)
        if not d:continue
        sign=i
        if dot(B,u)!=Y:continue
        v=u&B
        key=(v,int(d>0))
        if key not in labels or labels[key][1]<abs(d):labels[key]=(i,abs(d))
    need(sign is not None,'no distinguishing probe')
    def side():
        x=ask(sign,True)
        need(x in [dot(t,P[sign])for t in U],'orientation disagreement')
        return int(x==dot(U[1],P[sign]))
    def ask2(key):
        v,h=key
        i,d=labels[key]
        return ask(i)-dot(U[h^1],P[i])-shift
    def axis(v):return min(v,B^v) if balanced else v
    def classes(keys):return {axis(v):(v,h) for v,h in keys}
    def finish(r,keys,exclude=()):
        # Once A is known, one marked representative probes its whole axis.
        possible=set(bits(B)) if Y==1 else ({B^v for v in bits(B)} if not balanced else
            {v|w for v in bits(B) for w in bits(B) if v<w})
        possible={t for t in possible if axis(t) not in exclude}
        for d,key in classes(keys).items():
            if len(possible)<=1:break
            if d in exclude:continue
            v,h=key
            s=ask2(key)-labels[key][1]*int(r==h)
            possible={t for t in possible if dot(v,t)-shift==s}
        need(possible,'inconsistent comparisons')
        if len(possible)==1:return U[r]|next(iter(possible))
        return None
    strong=next((k for k,(_,d) in labels.items()if d>=2),None)
    if strong:
        v,h=strong
        d=labels[strong][1]
        s=ask2(strong)
        if balanced and d==2 and s==2:
            r=side()
            return U[r]|(v if r!=h else B^v)
        r=h if s>=d else h^1
        t=s-d*int(r==h)
        if t==1+int(balanced):return U[r]|v
        if balanced and not t:return U[r]|(B^v)
        return finish(r,labels,{axis(v)})
    for h in range(2):
        T=classes(k for k in labels if k[1]==h)
        if len(T)<2+int(balanced):continue
        F=list(T.values())
        v,w=F[:2]
        s,t=ask2(v),ask2(w)
        if not balanced:
            if s==0 and t==0:return finish(h^1,labels,{v[0],w[0]})
            if s==2:return U[h]|v[0]
            if t==2:return U[h]|w[0]
            if t==0:return U[h^1]|v[0]
            if s==0:return U[h^1]|w[0]
            return finish(h,labels,{v[0],w[0]})
        # Each of the first two answers, less one, is in {-1,0,1}+orientation.
        W={z|j for z in bits(B)for j in bits(B) if j>z}
        candidates=[(r,y)for r in (0,1)for y in W if
          (int(r==h)+dot(y,v[0]),int(r==h)+dot(y,w[0]))==(s,t)]
        need(1<=len(candidates)<=2,'balanced comparison')
        if len(candidates)>1:
            if candidates[0][0]!=candidates[1][0]:
                z=side();candidates=[q for q in candidates if q[0]==z]
            else:
                z=ask2(F[2])
                candidates=[q for q in candidates if int(q[0]==h)+dot(q[1],F[2][0])==z]
        need(len(candidates)==1,'balanced residual')
        j,y=candidates[0];return U[j]|y
    r=side()
    keys=([k for k in labels if k[1]==r] if balanced or b==3 else labels)
    return finish(r,keys)

def middle(M,T,P,read,stats):
    """X has cardinality T on M. P = earlier columns on the same positions.
    read(mask) = intersection of X with the named earlier columns, inside M.
    """
    r=M.bit_count()
    need(2<=T<=r-2 and r>=5,'middle cardinality')
    def miss(reason):
        stats['miss_'+reason]+=1
        return None
    j=next((i for i,p in enumerate(P)if 2<=dot(M,p)<=r-3),None)
    if j is None:
        if T!=r-2:return miss('primary')
        j=next((i for i,p in enumerate(P)if dot(M,p)==r-2),None)
        if j is None:return miss('first')
    A=P[j]&M;B=M^A;a=A.bit_count();b=r-a
    x=read(1<<j);y=T-x
    need(0<=x<=a and 0<=y<=b,'bad projected totals')
    def ask(i,partial=False):
        return read((1<<i)|((1<<j)if partial else 0))
    if b==2 and y==1:
        stats['rook']+=1
        C=rook(A,B,P,ask)
        return miss('rook') if C is None else C
    two=(0<x<a and 0<y<b and not (2<=y<=b-2 and b>=5))
    U=linear(P,A,x,lambda i:ask(i,True),two)
    if not U:return miss('left')
    if len(U)==2:
        stats['six' if b==4 and y==2 else 'side']+=1
        C=coupled(A,B,y,U,P,ask)
        return miss('coupled') if C is None else C
    left=U[0]
    def right(z):
        t=left
        for k in bits(z):t&=P[k.bit_length()-1]
        return read(z)-t.bit_count()
    if 2<=y<=b-2 and b>=5 and 0<x<a:
        stats['recursive']+=1
        v=middle(B,y,P,right,stats)
        return None if v is None else left|v
    Z=linear(P,B,y,lambda i:right(1<<i))
    return left|Z[0] if Z else miss('right')

def stream(n,m,sizes,read,stats,detail):
    """Append one column, charging only new linearly independent observations."""
    M=(1<<m)-1
    D=[0]*m
    for j,v in enumerate(sizes):
        H=Span(M)
        H.take(M,lambda:v)
        old=tuple(sum(1<<b for b,x in enumerate(D) if x>>i&1) for i in range(j))
        def oracle(t):
            need(0<t<1<<j and t.bit_count()<=2,'probe width')
            w=M
            for q in bits(t):w&=old[q.bit_length()-1]
            return H.take(w,lambda:read(t|1<<j))
        if not v:z=0
        elif v==m:z=M
        else:z=middle(M,v,old,oracle,stats)
        need(H.rank()<=m-1,'no saved test')
        if z is None:
            # Continue the *same* measurement space. Already known linear
            # combinations are never charged twice.
            N=(1<<j)-1
            W=Counter(D)
            Z=Plan({x^N for x in W})
            def btest(t):
                w=sum(1<<i for i,x in enumerate(D)if x&t==t)
                return H.take(w,lambda:read(t|1<<j))
            f=Z.invert({t:btest(t)for t in Z.B})
            Q=[]
            for x,h in W.items():
                r=f[N^x]
                need(0<=r<=h,'inconsistent split')
                Q.extend([x]*(h-r)+[x|1<<j]*r)
            # Keep the old labels on every earlier column. Equal prefixes may split.
            rem=Counter(Q)
            z=0
            for b,x in enumerate(D):
                t=x|1<<j
                if rem[t]:
                    z|=1<<b
                    rem[t]-=1
                else:rem[x]-=1
            need(not any(rem.values()),'wrong split')
            stats['innovations']+=1
            need(z not in old,'charged repeated word')
        need(z.bit_count()==v and not z&~M and H.rank()<=m and
           all(dot(z,w)==u for w,u in H.known.items()),'not a realizing vector')
        D=[x|(((z>>i)&1)<<j)for i,x in enumerate(D)]
        if detail:stats['rank_'+str(H.rank())]+=1
    need(stats['innovations']<=min(3*m*m,(1<<m)-2*m-2),'innovation bound')
    return sorted(D)

def solve(n,m,read,stats,detail):
    if n<=4 or m<=5:return five.solve(n,m,read)
    if m==6:return six.solve(n,read)
    a=[read(1<<i)for i in range(n)]
    i=next((j for j,t in enumerate(a) if t in (1,m-1)),None)
    if i is None:return stream(n,m,a,read,stats,detail)
    # A singleton or its complement identifies one return. Its projection is
    # learned using n-1 pair moments, the other m-1 rows by recursion.
    stats['peel']+=1
    p=1<<i;lo=p-1
    def lift(s):return (s&lo)|((s&~lo)<<1)
    seed=0
    for j in range(n-1):
        u=lift(1<<j);x=read(p|u)
        b=x if a[i]==1 else read(u)-x
        need(b in (0,1),'singleton')
        seed|=b<<j
    def rest(t):return read(lift(t))-int(t&seed==t)
    Q=solve(n-1,m-1,rest,stats,detail)
    return sorted([lift(seed)|(p if a[i]==1 else 0)]+
                  [lift(d)|(0 if a[i]==1 else p) for d in Q])

def recover(n,m,work,detail=False):
    """Known n, m, only the exact worst wait W on demand. No rank restriction."""
    bd=estimate(n,m);probes={};stats=Counter()
    def read(s):
        need(0<s<1<<n and s.bit_count()<=bd['width'],'test overflow')
        if s not in probes:
            u=work(s)
            need(type(u)is int and 0<=u+s.bit_count()-n<=m,'invalid waiting time')
            probes[s]=u+s.bit_count()-n
        return probes[s]
    D=solve(n,m,read,stats,detail)
    need(len(D)==m and all(0<=x<1<<n for x in D) and all(
       sum(t&s==s for t in D)==f for s,f in probes.items()),'replay failure')
    need(len(probes)<=bd['upper'],'cost bound')
    L=sorted(((1<<n)-1)^x for x in D)
    z=dict(n=n,m=m,**bd,used=len(probes),peak=max((s.bit_count()for s in probes),default=0),
           late=L,price=price(n,L),stats=dict(stats))
    if detail:z['tests']=[[s,v+n-s.bit_count()]for s,v in probes.items()]
    return z

def demo(n,L,detail=False):
    def work(s):return n-s.bit_count()+sum(not t&s for t in L)
    z=recover(n,len(L),work,detail)
    need(z['late']==sorted(L),'actual row disagreement')
    return z
