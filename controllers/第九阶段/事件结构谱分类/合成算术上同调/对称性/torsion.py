"""All symmetries of the support-labelled eight-return interface.
Group elements are (permutation on d,a,b,c fixing d, identity flips at source).
Compute the orientation class on the quotient, and the lift on the whole group.
"""
from collections import Counter,deque
from functools import lru_cache
from itertools import permutations,product
from pathlib import Path
import json,sys
sys.path.insert(1,str(Path(__file__).resolve().parent.parent))
from basis import need
P=tuple((0,)+p for p in permutations(range(1,4)))
ID=P[0]
U=tuple(product(P,range(16)))
WHERE={g:i for i,g in enumerate(U)}
def compose(p,q):return tuple(p[i]for i in q)
def act(p,t):return p[t+1]-1
def sign(p):return 1 if (act(p,1)-act(p,0))%3==1 else -1
def beta(p):return act(p,0)
def c(p,q):
    n=beta(p)+sign(p)*beta(q)-beta(compose(p,q))
    need(n%3==0,'nonintegral extension')
    return n//3
def mul(g,h):
    p,i=g;q,j=h
    return compose(p,q),j^sum(((i>>t)&1)<<k for k,t in enumerate(q))
T=tuple(tuple(WHERE[mul(g,h)]for h in U)for g in U)

def enumerate_subgroups():
    known={frozenset([0]):()}
    waiting=deque(known)
    while waiting:
        H=waiting.popleft()
        extra=set(range(96))-H
        while extra:
            u=min(extra)
            extra.difference_update(T[x][u]for x in H)
            gens=(*known[H],u)
            queue=list(H);K=set(H)
            for x in queue:
                for y in gens:
                    z=T[x][y]
                    if z not in K:K.add(z);queue.append(z)
            L=frozenset(K)
            if L not in known:
                known[L]=gens;waiting.append(L)
    for H in known:need(all(T[a][b]in H for a in H for b in H),'not a group')
    return known

def projection(H):return tuple(sorted({U[t][0] for t in H}))
@lru_cache(None)
def cohomology(H):
    n=len(H)
    Z=set()
    for v in product(range(3),repeat=n):
        b=dict(zip(H,v))
        if all((b[g]+sign(g)*b[h]-b[compose(g,h)])%3==0 for g in H for h in H):Z.add(v)
    B={tuple(((1-sign(g))*a)%3 for g in H)for a in range(3)}
    flag=tuple(beta(p)for p in H)
    fixed=[t for t in range(3) if all(act(p,t)==t for p in H)]
    need(B<=Z and flag in Z and (flag in B)==bool(fixed),'coboundary test')
    d=int(not fixed)
    need(len(Z)==len(B)*3**d,'dimension')
    # The lift d beta / 3. Check both cocycle law and an integral witness.
    need(all(sign(p)*c(q,r)-c(compose(p,q),r)+c(p,compose(q,r))-c(p,q)==0
             for p,q,r in product(H,repeat=3)),'integral cocycle law')
    need(all(3*c(p,q)==beta(p)+sign(p)*beta(q)-beta(compose(p,q))
             for p,q in product(H,repeat=2)),'annihilation')
    if d:
        p=next(p for p in H if sign(p)==1 and p!=ID)
        need(sum(c(q,p)for q in (ID,p,compose(p,p)))%3!=0,'order-three evaluation')
    else:
        a=fixed[0]
        v={p:(beta(p)+(sign(p)-1)*a)//3 for p in H}
        need(all(c(p,q)==v[p]+sign(p)*v[q]-v[compose(p,q)]
                 for p,q in product(H,repeat=2)),'not a coboundary')
    return dict(projection=n,cocycles=len(Z),coboundaries=len(B),fixed=fixed,dimension=d,
                window=[43+4*d,45+5*d],cycle=[50+4*d,52+5*d])

def conjugate(g,h):return mul(g,mul(h,g))  # g is a flip
def despin(H):
    u=next(i for i in H if U[i][0]!=ID and sign(U[i][0])==1)
    v=T[u][u]
    need(v in H and T[T[v][v]][v]==0 and v!=0,'no lift of order three')
    z=U[v]
    u=next(i for i in range(16)if conjugate((ID,i),z)==(z[0],0))
    return [v,u]

def audit():
    need(U[0]==(ID,0)and len(U)==96,'group')
    for p in P:
        for x in range(3):need(act(p,x)==(sign(p)*x+beta(p))%3,'affine action')
    for g,h in product(range(96),repeat=2):
        a,b=U[g];p,r=U[h]
        for i in range(4):
            q,k=U[T[g][h]]
            need(q[i]==a[p[i]] and (k>>i&1)==((b>>p[i]&1)^(r>>i&1)),'wrong multiplication')
    sub=enumerate_subgroups()
    data=[]
    for H,G in sub.items():
        Y=projection(H)
        z=cohomology(Y)
        rows=[U[y]for y in H if U[y][0]==ID]
        need(all(mul(k,k)==(ID,0)for k in rows)and len(rows)*len(Y)==len(H),'kernel')
        lift=despin(H)if z['dimension']else None
        data.append(dict(generators=G,order=len(H),lanes=[P.index(p)for p in Y],
                         witness=lift,**z))
    return dict(subgroups=len(sub),by_image=dict(Counter(t['projection']for t in data)),
                dimensions=dict(Counter(t['dimension']for t in data)),records=data)

if __name__=='__main__':print(json.dumps(audit(),indent=2))
