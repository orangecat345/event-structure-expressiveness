"""A prime test with guards and updates reading only raw occurrence projections."""
from itertools import product, combinations
from static_net import System, g, four, p, enumerate_words, cross_check
from lift import insert, cl, DUAL, actions, local, lifted, verify_local, match, templates
from binary import cube


class Projection(System):
    def __init__(self,n,size,edges):
        super().__init__(n,size,edges,False)
        self.extra={e:set() for e in self.events}
        for (v,w),(i,j) in edges.items():
            a,b,c,e=four(v,w,i,j)
            self.excl[b].remove(c)
            self.excl[c].remove(b)
            self.extra[b].add(c)

    def views(self,e,F):
        gv,uv=super().views(e,F)
        if e[0]=='p':
            _,v,w=e
            _,b,_,_=four(v,w,*self.edges[v,w])
            gv=frozenset((b,g(w))) & F
        if e[0]=='x':uv=uv | (self.extra[e]&F)
        return gv,uv

    def role(self,F):
        choices=sorted(a for a in F if a[0]=='x')
        if len(choices)==2:
            (_,v,l),(_,w,k)=choices
            i,j=self.edges[v,w]
            if (l,k)==(j,i):return 'T',i,j
        return super().role(F)


def wire(net,L):
    for (v,w),(i,j) in net.edges.items():
        a,b,c,e=four(v,w,i,j)
        def pair(x,y,l,equal=True):
            assert l in L[x] and l in L[y]
            assert (net.views(l,frozenset(x))[1]==net.views(l,frozenset(y))[1])==equal
            return x+(l,),y+(l,)
        a0,b0=pair((g(v),a),(g(v),b),g(w))
        c0,e0=pair((g(w),c),(g(w),e),g(v))
        U,V=pair(a0,b0,e)
        W,T=pair(a0,b0,c)
        W2,U2=pair(c0,e0,a)
        T2,V2=pair(c0,e0,b,False)
        for X,Y in ((U,U2),(V,V2),(W,W2),(T,T2)):assert set(X)==set(Y)
        assert p(v,w) in L[V] and p(v,w) not in L[T]
        assert net.views(p(v,w),frozenset(V))[0]==net.views(p(v,w),frozenset(T))[0]


def binary_tables(n,ordered=None):
    k=1<<(n-1)
    cols=cube(n)
    data={('root',):list(range(2*k,3*k))}
    for i in range(n):data['start',i]=cols[i]
    for i,j in (combinations(range(n),2) if ordered is None else ordered):
        T=cols[j]
        V=[z^(1<<j) for z in T]
        U,W=[None]*k,[None]*k
        left={q:r for r,q in enumerate(cols[i])}
        for y,q in enumerate(T):
            if q not in left:continue
            x=left[q]
            assert x!=y and U[x] is None and U[y] is None
            U[x],U[y]=V[y],T[y]
            W[x],W[y]=T[y],T[x]
        for role,row in zip('UVWT',(U,V,W,T)):
            assert None not in row and len(set(row))==k
            data[role,i,j]=row
        assert set(V).isdisjoint(T)
    return data


def verify_codes(net,L,mode):
    starts=1
    if mode=='many':
        data=binary_tables(net.n,set(net.edges.values()))
        starts=1<<(net.n-1)
    def q(h,r):
        role=net.role(h)
        if mode=='many':return data[role][r]
        if role[0]=='root':return net.n if mode=='one' else 2
        if role[0]=='start':return role[1] if mode=='one' else 0
        a,i,j=role
        if mode=='one':return i if a in ('V','W') else j
        if a=='U':
            last=next(u for u in reversed(h) if u[0]=='x')
            return int(last[2]==j)
        return int(a=='V')
    G,D,images={},{},{}
    for h,out in L.items():
        F=frozenset(h)
        assert len({q(h,r) for r in range(starts)})==starts
        for r in range(starts):
            z=q(h,r)
            images.setdefault((r,F),set()).add(z)
            for e in net.events:
                if e in F:continue
                gv,uv=net.views(e,F)
                insert(G,(z,e,gv),e in out)
                if e in out:insert(D,(z,e,uv),q(h+(e,),r))
    assert max(map(len,images.values()))==(2 if mode=='loose' else 1)
    assert len(set().union(*images.values()))==(net.n+1 if mode=='one' else 3*starts)


def extend(k,S):
    """Forward closure in the graph of local swap classes."""
    up=set(S)
    for h in sorted(DUAL[k],key=len):
        if cl(k,h) in up:
            up.update(cl(k,h+e) for e in actions(k) if h+e in DUAL[k])
    return up


def terminal(k,keys,r):
    dom={x for x,y in r}
    up=extend(k,{y for x,y in r})
    assert dom.isdisjoint(up)
    U,V,W=templates(keys,r)
    T={h:U[h] if h in up else ('T',r,h) for h in keys}
    assert set(T.values()).isdisjoint(V.values())
    assert all(W[x]==T[y] for x,y in r)
    verify_local(k,(U,V,W,T))
    return U,V,W,T


def lifted_rows(k,L):
    base,_=lifted(k)
    return [{h:(q,m+len(h)) for h,q in row.items()}
            for m in reversed(range(L)) for row in base]


def catalogue(k,lengths=4):
    rows=lifted_rows(k,lengths)
    verify_local(k,rows)
    cache={}
    best=(0,None)
    keys=list(rows[0])
    for i,j in combinations(range(len(rows)),2):
        r=match(rows[i],rows[j])
        if r not in cache:cache[r]=terminal(k,keys,r)
        if len(r)>best[0]:best=len(r),(i,j)
    print(k,len(rows),'ordered rows',len(cache),'four-corner templates, largest contact',best[0])
    i,j=best[1]
    other=next(t for t in range(len(rows)) if t!=i and t!=j)
    return [rows[t] for t in sorted((i,j,other))]


def replay(k,net,L,rows):
    keys=list(rows[0])
    data={('root',):{h:('root',h) for h in keys}}
    for i,row in enumerate(rows):data['start',i]=row
    for i,j in combinations(range(net.n),2):
        r=match(rows[i],rows[j])
        for a,row in zip('UVWT',terminal(k,keys,r)):data[a,i,j]=row
    G,D,seen={},{},{}
    def code(h,b):return data[net.role(b)][cl(k,h)]
    for h,b in product(DUAL[k],L):
        q=code(h,b)
        F=frozenset(b)
        insert(seen,(cl(k,h),F),q)
        for e in actions(k):
            if e in h:continue
            insert(G,(q,e,local(k,h,e)),h+e in DUAL[k])
            if h+e in DUAL[k]:insert(D,(q,e,None),code(h+e,b))
        for e in net.events:
            if e in F:continue
            gv,uv=net.views(e,F)
            insert(G,(q,e,gv),e in L[b])
            if e in L[b]:insert(D,(q,e,uv),code(h,b+(e,)))
    print(k,'projection joint pairs',len(L)*len(DUAL[k]),'guard keys',len(G),
          'update keys',len(D),'codes',len(set(seen.values())))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    # Reusing the unordered modular lift would create an actual V/T clash.
    base,_=lifted('X')
    sig=match(base[0],base[28])
    assert sig=={('da',''),('dac','c')}
    assert 'da' in extend('X',{y for x,y in sig})
    print('unordered negative control, da contacts the empty class')
    sample={(0,1):(0,1),(0,3):(0,2),(1,2):(1,2),(2,3):(0,1)}
    for n,v,E in ((2,2,{(0,1):(0,1)}),(3,4,sample)):
        net=Projection(n,v,E)
        L=enumerate_words(net)
        path,inc,marks,cls=cross_check(net,L,True)
        wire(net,L)
        print('projection PES',n,'columns',len(L),'words',cls,'classes',marks,'marks',
              path,'components',inc,'incidences')
        for mode in ('one','loose','many'):verify_codes(net,L,mode)
        if n==3:
            for k in 'XYZ':replay(k,net,L,catalogue(k))
    for n in range(2,11):binary_tables(n)
    print('projection binary tables through 10 columns')


if __name__=='__main__':check()
