"""Prime and stable-bundle contexts, their static networks, and the layer graphs."""
from itertools import combinations,product
from collections import defaultdict


def step(graph):
    """A graph excluding one more label. Only materialize the two-label case."""
    v,edges,colors=graph
    assert v<=3
    blocks=list(product(range(v),repeat=v))
    m=v+len(blocks)
    result={(j*v+s,j*v+t):l for j in range(m) for (s,t),l in edges.items()}
    for j,slots in enumerate(blocks,v):
        for i,x in enumerate(slots):result[i*v+x,j*v+i]=colors
    return m*v,result,colors+1


def test_graph(graph):
    v,edges,colors=graph
    assert all(0<=s<t<v and l in range(colors) for (s,t),l in edges.items())
    assert all(not all(e in edges for e in combinations(z,2))
               for z in combinations(range(v),3))
    assert all(any(labels[s]==labels[t]==l for (s,t),l in edges.items())
               for labels in product(range(colors),repeat=v))
    print('forcing graph',colors,'labels',v,'vertices',len(edges),'edges',
          colors**v,'assignments')


def layers():
    first=(2,{(0,1):0},1)
    second=step(first)
    test_graph(first)
    test_graph(second)
    return first,second


def g(v):return ('g',v)
def x(v,i):return ('x',v,i)
def p(v,w):return ('p',v,w)
def r(v,w):return ('r',v,w)
H=('h',)


def four(v,w,i,j):return x(v,i),x(v,j),x(w,i),x(w,j)


class System:
    def __init__(self,n,size,edges,bundle):
        assert all(0<=v<w<size and 0<=i<n and 0<=j<n and i!=j
                   for (v,w),(i,j) in edges.items())
        assert all(not all(e in edges for e in combinations(z,2))
                   for z in combinations(range(size),3))
        self.n,self.size,self.edges,self.bundle=n,size,edges,bundle
        self.events=[H]+[g(v) for v in range(size)]
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        for v in range(size):
            row=[x(v,i) for i in range(n)]
            self.events.extend(row)
            for e in row:
                self.before[e].add(g(v))
                self.forbid(H,e)
            for a,b in combinations(row,2):self.forbid(a,b)
        for v,w in combinations(range(size),2):
            if (v,w) not in edges:
                self.forbid(g(v),g(w))
                continue
            i,j=edges[v,w]
            a,b,c,e=four(v,w,i,j)
            for u in range(n):
                if u not in (i,j):
                    self.forbid(x(v,u),g(w))
                    self.forbid(x(w,u),g(v))
            self.forbid(b,c)
            self.events.append(p(v,w))
            self.before[p(v,w)].update([b,e])
            if bundle:
                self.events.append(r(v,w))
                self.before[r(v,w)].update([g(v),g(w)])
                self.option[r(v,w)]=frozenset((b,c))
                self.before[p(v,w)].add(r(v,w))
        assert all(v in self.excl[u] for b in self.option.values()
                   for u,v in combinations(b,2))

    def forbid(self,a,b):
        self.excl[a].add(b)
        self.excl[b].add(a)

    def ready(self,F):
        return {v for v in self.events if v not in F and self.before[v]<=F
                and not self.excl[v]&F and (v not in self.option or self.option[v]&F)}

    def processes(self):
        """Local trace sets for binary CSP synchronisation or ACP partial offers."""
        for e in self.events:
            for v in sorted(self.before[e]):yield ((v,e),)
            for v in sorted(self.excl[e]):
                if v<e:yield ((v,),(e,))
            if e in self.option:yield tuple((v,e) for v in sorted(self.option[e]))
            if not (self.excl[e] or self.before[e] or e in self.option):yield ((e,),)

    def views(self,e,F):
        gates=frozenset(t for t in F if t[0]=='g')
        guard=F
        if e==H:guard=None
        if e[0]=='p':
            _,v,w=e
            if self.bundle:guard=r(v,w) in F
            else:
                a,b,c,t=four(v,w,*self.edges[v,w])
                guard=({a,c}<=F or {b,t}<=F)
        return guard,gates if e[0]=='x' else None

    def role(self,F):
        choices=sorted(a for a in F if a[0]=='x')
        if not choices:return ('root',)
        if len(choices)==1:return ('start',choices[0][2])
        assert len(choices)==2
        (_,v,l),(_,w,k)=choices
        i,j=self.edges[v,w]
        return ({(i,j):'U',(j,j):'V',(i,i):'W'}[l,k],i,j)


def enumerate_words(net):
    L={}
    todo=[()]
    while todo:
        h=todo.pop()
        F=frozenset(h)
        L[h]=net.ready(F)
        todo.extend(h+(e,) for e in L[h])
    assert set().union(*map(set,L))==set(net.events)
    assert max(map(len,L))==(6 if net.bundle else 5)
    return L


def cross_check(net,L,full_acp=False):
    """Compare languages, all reachable configurations, participant marks and offers."""
    from itertools import chain
    paths=list(net.processes())
    local=[{w[:t] for w in expr for t in range(len(w)+1)} for expr in paths]
    alph=[set(chain.from_iterable(expr)) for expr in paths]
    participants={e:{t for t,A in enumerate(alph) if e in A} for e in net.events}
    assert all(participants.values())
    marks=set()
    for h,enabled in L.items():
        states=[tuple(e for e in h if e in A) for A in alph]
        permitted=[{e for e in A if s+(e,) in P} for A,s,P in zip(alph,states,local)]
        ready={e for e in net.events if all(e in permitted[t] for t in participants[e])}
        assert ready==enabled
        if full_acp:
            # Rebuild every union of disjoint participant offers for this label.
            for e in net.events:
                possible={frozenset()}
                for t in participants[e]:
                    if e in permitted[t]:possible|={v|{t} for v in possible}
                assert (participants[e] in possible)==(e in enabled)
        for e,f in combinations(sorted(enabled),2):
            independent=not participants[e]&participants[f]
            assert independent==(f in L[h+(e,)] and e in L[h+(f,)])
            if independent:marks.add((h,e,f))
    # All histories of each reached event set are joined by marked swaps.
    group={h:h for h in L}
    def head(h):
        while group[h]!=h:h=group[h]
        return h
    for h in L:
        for i in range(len(h)-1):
            e,f=h[i:i+2]
            if (h[:i],min(e,f),max(e,f)) in marks:
                other=h[:i]+(f,e)+h[i+2:]
                assert other in L
                group[head(h)]=head(other)
    classes={}
    for h in L:assert classes.setdefault(frozenset(h),head(h))==head(h)
    return len(paths),sum(map(len,alph)),len(marks),len(classes)


def wiring(net,L):
    """Two equalities in a pair of layers imply incompatible fresh queries."""
    for (v,w),(i,j) in net.edges.items():
        a,b,c,e=four(v,w,i,j)
        def pair(y,z,q):
            assert q in L[y] and q in L[z]
            assert net.views(q,frozenset(y))[1]==net.views(q,frozenset(z))[1]
            return y+(q,),z+(q,)
        a0,b0=pair((g(v),a),(g(v),b),g(w))
        c0,e0=pair((g(w),c),(g(w),e),g(v))
        U,V=pair(a0,b0,e)
        W,U2=pair(c0,e0,a)
        assert set(U)==set(U2)
        if net.bundle:V,W=pair(V,W,r(v,w))
        assert p(v,w) in L[V] and p(v,w) not in L[W]
        assert net.views(p(v,w),frozenset(V))[0]==net.views(p(v,w),frozenset(W))[0]
