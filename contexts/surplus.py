"""Extra starts separate b and iota. Replay raw flags, blind writes and all fresh guards."""
from collections import defaultdict
from itertools import combinations


def family(m,d):
    assert 2<=d<=m//2
    v=['v'+str(i) for i in range(m)]
    a=['a'+str(i) for i in range(m)]
    n=(m-1).bit_length()
    p=['p'+str(i) for i in range(n)]
    q=['q'+str(i) for i in range(n)]
    tests=set(p+q+['r'])
    E=set(v+a+['z','w'])|tests
    vis={e:E-{e} for e in E}
    for i in range(n):
        vis[p[i]]=(tests|{'z'}|set(a))-{p[i]}
        vis[q[i]]=(tests|{'z'}|set(v))-{q[i]}
    vis['r']=(tests|{'w'})-{'r'}
    L={():set()}
    def add(*h):
        L[h[:-1]].add(h[-1])
        L[h]=set()
    for i in range(m):
        for e,probes in [(v[i],p),(a[i],q)]:
            add(e)
            add(e,'z')
            for b in range(n):
                if (i>>b)&1:add(e,'z',probes[b])
        if i<d:
            add(v[i],'w')
            add(v[i],'w','r')
        for j in range(m):
            if i==j:continue
            add(v[i],a[j])
            add(v[i],a[j],'w')
    assert len({frozenset(h) for h in L})==len(L)
    # Directly check every lower-bound probe path.
    def conflict(h,g,t):
        assert t in L[h] and t not in L[g] and t not in g
        assert vis[t].intersection(h)==vis[t].intersection(g)
    for letters,probes in [(v,p),(a,q)]:
        for i,j in combinations(range(m),2):
            b=(i^j).bit_length()-1
            conflict((letters[j],'z'),(letters[i],'z'),probes[b])
    for h in range(d):
        for i in range(m):
            for j in range(m):
                if i!=j:conflict((v[h],'w'),(v[i],a[j],'w'),'r')
    return E,vis,L


def price(m,d,k,keep):
    if keep:return m*k+((d-1)*k+m-1)//m
    return m*k+int(k%2==1 and (m-d)*k<m*((k+1)//2)-1)


def table(m,d,k,keep):
    """A common partial update table. Disabled inputs need no assigned successor."""
    K=price(m,d,k,keep)
    if not keep and K>m*k:
        R,U=table(m,d,1,True)
        if k>1:
            S,V=table(m,d,k-1,False)
            R.extend(s+m+1 for s in S)
            U.update({(x+m+1,e):y+m+1 for (x,e),y in V.items()})
        return R,U
    A=[list(range(i*k,(i+1)*k)) for i in range(m)]
    C=list(range(d*k,K))
    U={}
    if keep:
        extra=K-m*k
        r=[k-extra]+[0]*(m-1)
        R=A[0][:r[0]]+list(range(m*k,K))
        t=[sum(r)-ri for ri in r]
    else:
        r=[(k+1)//2]+[k//2]*(m-1)
        R=[x for i in range(m) for x in A[i][:r[i]]]
        t=[k-ri for ri in r]
    assert len(R)>=k and sum(t)<=len(C)
    for i in range(m):
        for idx,x in enumerate(R):U[x,'v'+str(i)]=A[i][idx%k]
    left=[C[sum(t[:j]):sum(t[:j+1])] for j in range(m)]
    spare=list(range(d*k))+C[sum(t):]
    for j in range(m):
        key='a'+str(j)
        for i in range(m):
            if i==j:continue
            fill=left[j][:r[i]]
            Y=(fill+[y for y in C if y not in fill])[:k]
            for x,y in zip(A[i],Y):U[x,key]=y
        free=[x for x in R if (x,key) not in U]
        assert len(free)==k-t[j] and len(spare)>=len(free)
        for x in free:U[x,key]=spare.pop()
        assert len({U[x,key] for x in R})==k
    return R,U


def replay(m,d,k,keep,system):
    R,U=table(m,d,k,keep)
    E,vis,L=system
    G,D,V={},{},defaultdict(set)
    def put(table,key,value):
        assert table.setdefault(key,value)==value
    for h,out in L.items():
        F=frozenset(h)
        for x in E-F:
            view=F&vis[x]
            for z in V[h] if h else R:
                put(G,(z,x,view),x in out)
                if x in out:
                    y=U[z,x] if x[0] in 'av' else z
                    put(D,(z,x),y)
                    V[h+(x,)].add(y)
    V[()]=set(R)
    assert set(V)==set(L) and min(map(len,V.values()))==k
    if keep:assert all(len(S)==k for S in V.values())
    assert set().union(*V.values())==set(range(price(m,d,k,keep)))
    return len(R),len(G),len(D)


def check():
    count=0
    for m in range(4,11):
        for d in range(2,m//2+1):
            system=family(m,d)
            for k in range(1,11):
                for keep in (False,True):
                    r,g,u=replay(m,d,k,keep,system)
                    count+=1
                    if (m,d,k,keep) in [(4,2,2,False),(4,2,4,True)]:
                        print(f'Surplus D(4,2): {len(system[0])} events, {len(system[2])} words, '
                              f'{k=} {keep=} starts={r} codes={price(m,d,k,keep)} guard/update keys={g}/{u}')
    print(f'Surplus tables: {count} replays m=4..10, d=2..floor(m/2), k=1..10, both models')


if __name__=='__main__':check()
