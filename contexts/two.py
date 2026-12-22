"""Exhaustive one- and two-image budgets for arbitrary raw masks on three identities."""
from blind import canon,data,diamonds,populations,replay,subsets_of_marks,words,dual
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from square_search import Formula
import json,lzma
from itertools import product
from functools import lru_cache

def systems():
    P=Counter()
    for L in populations()['Guarded']:
        for D in subsets_of_marks(diamonds(L)):
            P[canon(L,D)]+=1
    return sorted(P.items())


def key(x):
    return sum(1<<(ord(e)-97) for e in x)


def distinct_records(triplets):
    d={}
    for triple in product(*triplets):
        v=tuple(t[0] for t in triple)
        w=tuple(t[1] for t in triple)
        record=d.setdefault(v,[w,0])
        record[1]+=1
    return d


def profiles(w,s):
    L=words(w)
    E,order,F,C=data(L,frozenset(s))
    V=sorted(set(C.values()),key=lambda x:(len(x),x))
    n=len(V)
    gkeys=[];ukeys=[]
    for e in 'abc':
        masks=[z for z in range(8) if not z&key(e)]
        guards=[];acts=[]
        for z in masks:
            group=defaultdict(list)
            adj=set()
            for i,x in enumerate(V):
                if e in x:continue
                if x+e in L:
                    group[key(x)&z].append((i,V.index(C[x+e])))
                    for h,y in enumerate(V):
                        if e in y or y+e in L or (key(x)^key(y))&z:continue
                        adj.add((min(i,h),max(i,h)))
            guards.append((frozenset(adj),z))
            acts.append((tuple(sorted(tuple(t) for t in group.values() if len(t)>1)),z))
        gkeys.append(guards)
        ukeys.append(acts)
    G={}
    for row,(mask,num) in distinct_records(gkeys).items():
        adj=frozenset().union(*row)
        G.setdefault(adj,[mask,0])[1]+=num
    allpr={}
    for row,(update,cnt) in distinct_records(ukeys).items():
        groups=sum(row,())
        imp=[(i,j,x,y) for group in groups for (i,x),(j,y) in combinations(group,2)]
        for bad,(g,cnt2) in G.items():
            B=set(bad)
            for _ in range(3):
                n0=len(B)
                for i,j,x,y in imp:
                    if (min(x,y),max(x,y)) in B:B.add((i,j))
                if len(B)==n0:break
            need=tuple(sorted((i,j,x,y) for i,j,x,y in imp if (i,j) not in B))
            k=(tuple(sorted(B)),need)
            allpr.setdefault(k,[g,update,0])[2]+=cnt*cnt2
    assert sum(n for a,b,n in allpr.values())==4096
    return V,allpr


def rows(n,bad):
    T=[0]*n
    for i,j in bad:
        T[i]|=1<<j;T[j]|=1<<i
    return T


def clique(T):
    @lru_cache(None)
    def go(v):
        if v==0:return ()
        i=v.bit_length()-1
        return max(go(v^(1<<i)),(i,)+go(v&T[i]),key=len)
    return go((1<<len(T))-1)


def one(T,need,K):
    tar=[[] for _ in T]
    for a,b,c,e in need:
        assert a<b and e>b
        if c==e:continue
        tar[b].append((a,c,e))
    q=[-1]*len(T)
    linked=[[] for _ in T]
    def dfs(i,m):
        if i==len(T):return True
        avoid=T[i]&((1<<i)-1)
        mask=(1<<min(K,m+1))-1
        while avoid:
            b=avoid&-avoid;avoid-=b
            mask &= ~(1<<q[b.bit_length()-1])
        for j in linked[i]:mask&=1<<q[j]
        while mask:
            b=mask&-mask;mask-=b
            color=b.bit_length()-1
            q[i]=color
            adds=[]
            for j,x,y in tar[i]:
                if q[j]==color:
                    a,t=sorted((x,y))
                    linked[t].append(a)
                    adds.append(t)
            if dfs(i+1,max(m,color+1)):return True
            for t in adds:linked[t].pop()
        return False
    return tuple(q) if dfs(0,0) else None

def dominates(L,i,j):
    B=set(L[i][6])
    if not set(L[j][6])<=B:return False
    M0=set(L[i][7])
    return all((x,y) in B or (x,y,u,v) in M0 for x,y,u,v in L[j][7])

def commoncores(L,items):
    # items is sorted list of (i,K) to refute at budget K.
    gr=defaultdict(list)
    for i,K in items:gr[L[i][0],K].append(i)
    chosen={}
    for (idx,K),xs in gr.items():
        low=lambda i:len(L[i][6])*100+len(L[i][7])
        candidates=[]
        for i in sorted(xs,key=low):
            j=next((j for j in candidates if dominates(L,i,j)),None)
            if j is None:candidates.append(i);j=i
            chosen[i,K]=j
    return chosen
def ubroots(n,B,K):
    mat=rows(n,B)
    neigh=[h for h in range(n) if mat[0]>>h&1]
    t=len(clique([sum(1<<b for b,y in enumerate(neigh) if mat[x]>>y&1) for x in neigh]))
    return K-2*t

def projection_lp(n,B,N):
    # Use only nodes touched by a guard or a two-edge write.
    W=sorted({i for t in tuple(B)+tuple(N) for i in t})
    support=[0]
    index=rows(n,B)
    for x in W:
        support+=[s|(1<<x) for s in support if not s&index[x]]
    support=support[1:]
    masks={i:{j:1 for j,s in enumerate(support) if s>>i&1} for i in W}
    A=[(1,masks[i]) for i in W]
    for i,j,a,b in N:
        if a==b:continue
        for x,y,t,u in ((i,j,a,b),(j,i,b,a)):
            R={v:1 for v in masks[x] if v not in masks[y]}
            for v in masks[t]:
                if v not in masks[u]:R[v]=R.get(v,0)-1
            A.append((0,R))
    return [1]*len(support),A


def make_sat(w,s,g,u,k,r,K,anchors=()):
    L0=words(w);D=frozenset(s)
    E,seq,fut,cl=data(L0,D)
    V=sorted(set(cl.values()),key=lambda x:(len(x),x))
    n=len(V)
    f=Formula()
    a=range(K);b=range(r)
    z={(h,i):[f.var() for c in a] for h in range(n) for i in b}
    for row in z.values():f.add(*row);f.amo(row)
    if k==r and anchors:
        for t,x in enumerate(anchors):
            for i in b:f.add(z[x,i][t*k+i])
    else:
        for i in b:f.add(z[0,i][i])
    for x in range(n):
        if k==r:
            for c in a:f.amo([z[x,i][c] for i in b])
        else:
            arr=[]
            for c in a:
                v=f.var();arr.append(v)
                f.add(-v,*(z[x,i][c] for i in b))
            for row in combinations(arr,K-k+1):f.add(*row)
    H={};U={}
    for x,h in enumerate(V):
        for e in E:
            if e in h:continue
            j=ord(e)-97
            yes=h+e in L0
            for c in a:
                iden=e,key(h)&g[j],c
                if iden not in H:H[iden]=f.var()
                for i in b:f.add(-z[x,i][c],H[iden] if yes else -H[iden])
                if yes:
                    iden=e,key(h)&u[j],c
                    if iden not in U:
                        U[iden]=[f.var() for _ in a]
                        f.add(*U[iden])
                    target=V.index(cl[h+e])
                    for i in b:
                        for d,v in enumerate(U[iden]):f.add(-z[x,i][c],-v,z[target,i][d])
    return f,z

def check_proof(f,proof):
    assert proof
    db=[()]+[tuple(map(int,c.split()[:-1])) for c in f.clauses]
    for row in proof:
        assert all(type(t) is int for t in row)
        split=row.index(0)
        clause=tuple(row[:split])
        assert all(0<abs(x)<=f.n for x in clause)
        false=set(clause)
        ok=False
        for h in row[split+1:]:
            assert 0<h<len(db)
            t=None
            for x in db[h]:
                if x in false:continue
                assert t==None or t==x
                t=x
            if t is None:
                ok=True
                break
            assert -t not in false
            false.add(-t)
        assert ok
        db.append(clause)
    assert proof and db[-1]==()


def unpack(mask):
    return {a:''.join(e for e in 'abc' if m&key(e)) for a,m in zip('abc',mask)}


def check_upper(case,systems0,proposal,k):
    idx,wt,g,u,n,q,B,N=case
    w,s=systems0[idx][0]
    L=words(w)
    D=frozenset(s)
    _,seq,_,cl=data(L,D)
    V=sorted(set(cl.values()),key=lambda x:(len(x),x))
    assert len(proposal)==n*k
    out=[''.join(proposal[V.index(cl[x])*k+i] for x in seq) for i in range(k)]
    return replay(L,D,out,unpack(g),unpack(u))


def cases(base):
    unmatched=[]
    totals=Counter()
    seen={}
    num=0
    for idx,((w,s),mass) in enumerate(base):
        V,P=profiles(w,s)
        n=len(V)
        for (B,N),(g,u,mult) in P.items():
            num+=1
            T=rows(n,B)
            if B not in seen:seen[B]=len(clique(T))
            q=seen[B]
            assert q<=4
            z=one(T,N,q)
            if z:
                assert len(set(z))==q
                assert all(z[a]!=z[b] for a,b in B)
                assert all(z[a]!=z[b] or z[c]==z[d] for a,b,c,d in N)
                totals[q,2*q]+=mass*mult
            else:
                unmatched.append((idx,mass*mult,g,u,n,q,B,N))
    assert num==308712 and len(unmatched)==8142
    return unmatched,totals


def load_proof():
    return json.loads(lzma.decompress(Path(__file__).with_name('two.json.xz').read_bytes()))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    base=systems()
    assert len(base)==454 and sum(m for _,m in base)==2369
    L,counts=cases(base)
    print('Projection census: 454 orbits, 308712 constraint lists,',
          sum(counts.values()),'contracts attained by the clique bound')
    cert=load_proof()
    assert len(cert['rates'])==len(L)
    items=[]
    for i,case in enumerate(L):
        _,wt,_,_,n,q,B,N=case
        m=q+1
        z=one(rows(n,B),N,m)
        if not z:
            m+=1
            z=one(rows(n,B),N,m)
        assert z and check_upper(case,base,''.join(map(str,z)),1)==m
        K=check_upper(case,base,cert['rates'][i],2)
        assert 2*q<=K<=2*m
        counts[m,K]+=wt
        if K>2*q:items.append((i,K-1))
    Y=commoncores(L,items)
    nr=na=nd=0
    selected=set()
    for i,K in items:
        j=Y[i,K]
        assert (j,K) in Y and L[i][0]==L[j][0] and dominates(L,i,j)
        if j!=i:continue
        selected.add(str(i))
        idx,_,g,u,n,q,B,N=L[i]
        if str(i) in cert['dual']:
            c,A=projection_lp(n,B,N)
            assert 2*dual(c,A,cert['dual'][str(i)])>K
            nd+=1
        else:
            w,s=base[idx][0]
            proofs=cert['rup'][str(i)]
            bound=ubroots(n,B,K)
            assert len(proofs)==bound-1
            for r,p in enumerate(proofs,2):
                f,_=make_sat(w,s,g,u,2,r,K,clique(rows(n,B)))
                check_proof(f,p)
                nr+=1
                na+=len(p)
    assert selected==set(cert['dual'])|set(cert['rup'])
    assert len(selected)==932 and nd==807 and nr==175 and na==67994
    assert sum(counts.values())==2369*4096
    print('Projection proof:',len(items),'exclusions via',nd,'dual bounds,',
          len(selected)-nd,'finite cases,',nr,'proofs,',na,'RUP steps')
    print('Pair (M, M2=I2):',sorted(counts.items()))


if __name__=='__main__':check()
