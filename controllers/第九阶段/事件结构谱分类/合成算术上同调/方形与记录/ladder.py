"""Integer cochains of the path graph and an explicit inverse readout basis."""
from itertools import product
from math import prod
from square import steps,obs,need,shuffles
import json,sys

def test(k,p,z,t):
    n=0
    while obs(k,z) and n<t:
        z=steps(k,p,z,'P')
        n+=1
    return obs(k,z)
def word(k,p,j,w):
    z=k+1+j
    for a in w:z=steps(k,p,z,a)
    return z

def identity(a,b):
    n=len(a)
    return len(b)==n and all(len(r)==n for r in a+b)and all(
        sum(x*y for x,y in zip(u,v))==int(i==j)
        for i,u in enumerate(a)for j,v in enumerate(zip(*b)))

def ladder(p,detail=False):
    need(type(p)is int and p>=2,'ladder length')
    # Horizontal edges have zero coefficient. Column t is the t-step test.
    V=[ [test(2,p,word(2,p,0,w),t)for t in range(p)] for w in reversed(shuffles(p))]
    dif=[[V[i+1][t]-V[i][t]for t in range(1,p)]for i in range(p-1)]
    need(all(dif[i][t]==-int(i+t==p-2)for i,t in product(range(p-1),repeat=2)),
         'failure to detect a square')
    D=[[int(i==j)-int(i==j+1)for j in range(p)]for i in range(p)]
    need(identity(V[::-1],D)and identity(D,V[::-1]),'not an integral basis')
    # Mod out by gradients using the tree of horizontal edges and the first rung.
    # For each elementary edge cochain, subtract the exact part and reconstruct
    # the remainder from the oriented square sums.
    def reduce(top,low,v):
        loops=[low[i]+v[i+1]-top[i]-v[i]for i in range(p-1)]
        a=[0];b=[v[0]]
        for u,w in zip(low,top):a.append(a[-1]+u);b.append(b[-1]+w)
        restored=[b[i]-a[i]+sum(loops[:i])for i in range(p)]
        need(v==restored,'gradient')
    for i in range(3*p-2):
        g=[int(i==j)for j in range(3*p-2)]
        reduce(g[:p-1],g[p-1:2*p-2],g[2*p-2:])
    r=dict(p=p,vertices=2*p,edges=3*p-2,integral_rank=p-1,outcomes=p)
    if detail:r.update(vertical=V,periods=dif,inverse=D)
    return r

def tensor(ps):
    A=[ladder(p,True)for p in ps]
    indices=list(product(*(range(p)for p in ps)))
    def tensor_row(k,I,J):
        return prod(a[k][(p-1-i if k=='vertical'else i)][j]for i,j,p,a in zip(I,J,ps,A))
    M,D=([[tensor_row(k,I,J)for J in indices]for I in indices]for k in ('vertical','inverse'))
    need(identity(M,D)and identity(D,M),'tensor inverse')
    return dict(factors=ps,rank=len(M),tests=sum(p-1 for p in ps))

if __name__=='__main__':
    print(json.dumps(ladder(int(sys.argv[1])if len(sys.argv)>1 else 4,True),indent=2))
