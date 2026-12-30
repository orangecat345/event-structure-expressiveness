"""Recover and certify a hidden return incidence forest from a cut census.
Inputs are exact counts for visible registrations, not timings or enabled words.
Duplicate rows with the same neighbours are grouped. The underlying graph
is not promised to be a forest. Fractions throughout.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod
from basis import need,bits,price
from rankcounts import weights,count_log

def counts(Y):
    """No return names, no rank-resolved data except the two endpoints."""
    n=len(Y).bit_length()-1
    need(len(Y)==1<<n and n>0 and all(type(z) is int and z>0 for z in Y),'expected a positive cube')
    return dict(n=n,total=sum(Y),full=Y[-1],empty=Y[0],
                one=[sum(z for t,z in enumerate(Y) if t>>i&1) for i in range(n)],
                pairs=[[i,j,sum(z for t,z in enumerate(Y) if t>>i&1 and t>>j&1)]
                       for i,j in combinations(range(n),2)])

def components(n,L):
    # Maximal blocks of the visible graph after clique completion within each
    # inseparable component. In that graph an edge plus its common neighbours
    # is already one maximal block.
    U=(1<<n)-1
    A={i:1<<i for i in range(n)}
    for i,j in L:A[i]|=1<<j;A[j]|=1<<i
    C={A[i]&A[j] for i,j in L}
    C.update(1<<i for i in A if A[i]==1<<i)
    B=sorted(C)
    check=set();parts={i:i for i in range(n)}
    for t in B:
        v=[x.bit_length()-1 for x in bits(t)]
        for i,j in combinations(v,2):
            need((i,j) not in check,'overlap outside a single separator')
            check.add((i,j))
        p=[parts[i] for i in v]
        need(len(set(p))==len(p),'block cycle')
        old=set(p)
        parts={i:(min(p) if q in old else q) for i,q in parts.items()}
    need(check==set(L) and sum(1<<x for x in parts)==U,'not a block graph')
    return B

def skeleton(obs):
    n=obs['n'];N=obs['total'];a=obs['one']
    need(type(n) is int and 1<=n<=256 and type(N) is int and N>0 and len(a)==n and
         all(type(t) is int and 0<2*t<=N for t in a),'invalid marginal data')
    L=list(combinations(range(n),2))
    q=obs['pairs']
    need(len(q)==len(L) and all(len(x)==3 and all(type(i) is int for i in x) for x in q),
         'wrong number of pairs')
    both={(i,j):z for i,j,z in q}
    need(set(both)==set(L) and all(0<both[i,j]<min(a[i],a[j]) for i,j in L),
         'missing pair or impossible count')
    both.update({(j,i):both[i,j] for i,j in L})
    d={(i,j):N*(a[i] if i==j else both[i,j])-a[i]*a[j] for i in range(n) for j in range(n)}
    edges=[];seps=[]
    for i,j in L:
        need(d[i,j]>=0,'negative covariance')
        if not d[i,j]:continue
        eq=[]
        for k in range(n):
            if i==k or j==k:continue
            val=d[i,j]*d[k,k]-d[i,k]*d[k,j]
            need(val>=0,'negative conditional covariance')
            if not val:eq.append(k)
        if eq:seps.append([i,j,eq])
        else:edges.append((i,j))
    return components(n,edges),seps,both

def lower_upper(obs,B,both,details=False):
    """Lower full occupancy bound, upper empty occupancy bound.
    The full bound only needs n+O(n^2) exact numbers with no m.
    For the empty bound we test one order ending in each vertex.
    """
    N=obs['total'];a=obs['one']
    p=[F(i,N) for i in a]
    deg=[0]*len(a);L=F(1);H=F(1);log=[]
    for A in B:
        J=[x.bit_length()-1 for x in bits(A)]
        for i in J:deg[i]+=1
        lower=[];upper=[]
        for j in J:
            order=[i for i in J if i!=j]+[j]
            lower.append(p[j]*prod(F(both[i,j],a[j]) for i in order[:-1]))
            bound=F(1)
            for k,t in enumerate(order):
                bound-=p[t]*prod(F(a[t]-both[i,t],a[t]) for i in order[:k])
            upper.append(bound)
        need(min(upper)>0 and max(lower)<=1,'invalid block bounds')
        L*=min(lower)
        H*=max(upper)
        if details:log.append(dict(block=A,lower=list(map(str,lower)),upper=list(map(str,upper))))
    L/=prod(t**(d-1) for t,d in zip(p,deg))
    H/=prod((1-t)**(d-1) for t,d in zip(p,deg))
    return L,H,log

def collapsed_forest(n,rows):
    """Independent structural check on the incidence graph, grouping repeats."""
    d=list(range(n))
    for a in sorted(set(rows)):
        t=[d[i]for i in range(n)if a>>i&1]
        if len(t)!=len(set(t)):return False
        if t:d=[min(t) if x in t else x for x in d]
    return True

def forest_weight(n,rows,marked=0):
    """Tree elimination on actual rows. marked registrations must be present."""
    need(collapsed_forest(n,rows),'expected a forest')
    cnt=Counter(rows);k=cnt.pop(0,0)
    Q=list(cnt);adj=[[] for _ in range(n+len(Q))]
    for j,t in enumerate(Q,n):
        for i in range(n):
            if t>>i&1:adj[i].append(j);adj[j].append(i)
    seen=set()
    def rec(x,f):
        need(x not in seen,'not a forest')
        seen.add(x)
        a,b=((int(not marked>>x&1),1) if x<n else (1,(1<<cnt[Q[x-n]])-1))
        for y in adj[x]:
            if y==f:continue
            s,t=rec(y,x);a*=s+t;b*=s
        return a,b
    ans=1<<k
    for j in range(n):
        if j not in seen:ans*=sum(rec(j,-1))
    return ans

def simulate(n,rows):
    def w(s):return forest_weight(n,rows,s)
    return dict(n=n,total=w(0),full=w((1<<n)-1),empty=1<<len(rows),
        one=[w(1<<i) for i in range(n)],pairs=[[i,j,w((1<<i)|(1<<j))]
              for i,j in combinations(range(n),2)])

def logarithm(x):
    need(x.denominator==1,'fractional multiplicity')
    return count_log(x.numerator)

def recover(obs,details=False,check=True):
    """Either endpoint count suffices. With exact counts the output includes
    the multiplicity of the empty support, too. Recheck all reported moments
    when a forest exists. Rejection outside the family incurs no reconstruction.
    """
    B,S,q=skeleton(obs)
    L,H,log=lower_upper(obs,B,q,details)
    N=obs['total'];n=obs['n'];a=obs['one']
    need(N.bit_length()<=20000,'integer size cap')
    result=dict(n=n,blocks=B,separators=S,lower_full=str(L),upper_empty=str(H))
    if details:result['local']=log
    tests=[];e=None;m=None
    if 'full' in obs:
        e=count_log(obs['full'])
        need(N*L<=obs['full']<=N,'full lower bound fails')
        tests.append(N*L==obs['full'])
    if 'empty' in obs:
        m=count_log(obs['empty'])
        need(obs['empty']<=N*H<=N,'empty upper bound fails')
        tests.append(N*H==obs['empty'])
    need(tests and len(set(tests))==1,'inconsistent or absent endpoint')
    result['forest']=tests[0]
    if not result['forest']:return result
    p=[F(v,N) for v in a]
    private=[(1-t)/t for t in p]
    rows=[];gates=[]
    for A in B:
        J=[z.bit_length()-1 for z in bits(A)]
        if len(J)==1:continue
        ratios={F(a[i]*a[j],N*q[i,j]) for i,j in combinations(J,2)}
        need(len(ratios)==1,'inconsistent shared return')
        c=next(iter(ratios))
        need(max(p[i]for i in J)<c<1,'block probability')
        mA=logarithm(1+(1-c)/c/prod(1-p[i]/c for i in J))
        need(0<mA<=N.bit_length(),'missing return group')
        rows.extend([A]*mA)
        gates.append([A,str(c),mA])
        for i in J:private[i]*=(c-p[i])/(1-p[i])
    for i,z in enumerate(private):rows.extend([1<<i]*logarithm(z))
    if e is None:e=m-len(rows)
    need(e>=0 and (m is None or m==e+len(rows)) and 1<=e+len(rows)<=N.bit_length(),
         'incompatible number of returns')
    rows=sorted([0]*e+rows)
    if check:
        b=simulate(n,rows)
        keys=('total','one','full','empty')
        need(all(b[t]==obs[t] for t in keys if t in obs) and
             sorted(b['pairs'])==sorted(map(list,obs['pairs'])),'verification failed')
    return dict(**result,m=len(rows),late=rows,groups=gates,price=price(n,rows))
