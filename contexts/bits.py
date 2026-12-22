"""Block amplification using a differing bit and a shared early probe."""
from itertools import combinations,product
from collections import defaultdict,Counter,deque
from static_net import System,H
from lift import insert
import prime_grouped as pg
import prime_surplus as ps
import prime_joint as pj


def gate(t):return ('G',t)
def mark(e):return ('P',e)
def bit(z,j):return (z>>j)&1
def event(t,y,e):return (e[0],t,y,*e[1:])
def old(e):return (e[0],*e[3:])
def chosen(t,y,col):return event(t,y,pg.x(col[0],col[1]))
def local(t,y,v):return event(t,y,pg.g(v))


class Blocks(System):
    def __init__(self,base,p,n,edges):
        self.base=base
        self.p=p
        self.n=n
        self.blocks=range(1<<p)
        self.edges=edges
        self.events=[H]+[gate(t) for t in range(n)]
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        self.extra=defaultdict(set)
        self.read={H:set()}
        self.cross=defaultdict(set)
        self.gates={gate(t) for t in range(n)}
        assert all(0<=t<s<n for t,s in edges)
        assert not any(all(a in edges for a in combinations(y,2)) for y in combinations(range(n),3))
        V=[e for e in base.events if e[0]=='g']
        X=[e for e in base.events if e[0]=='x']
        for t,s in combinations(range(n),2):
            if (t,s) not in edges:self.forbid(gate(t),gate(s))
        for t in range(n):
            for y in self.blocks:
                def new(e):return H if e==H else event(t,y,e)
                for e in base.events:
                    if e==H:continue
                    a=new(e)
                    self.events.append(a)
                    self.before[a]={new(h) for h in base.before[e]}
                    for f in base.excl[e]:self.forbid(a,new(f))
                    if e[0]=='g':self.before[a].add(gate(t))
                    if e[0]=='x':
                        self.extra[a].update(self.gates)
                        self.extra[a].update(new(h) for h in V)
                        self.extra[a].update(new(h) for h in base.extra[e])
                    if e in base.read:self.read[a]={new(h) for h in base.read[e]}
                for z in range(y):
                    for h,k in product(V,repeat=2):self.forbid(new(h),event(t,z,k))
        for (t,s),(j,c0,c1) in edges.items():
            assert 0<=j<p and pg.x(*c0) in X and pg.x(*c1) in X
            for t0,s0 in ((t,s),(s,t)):
                for y in self.blocks:
                    v,i=(c0,c1)[bit(y,j)]
                    for g in V:
                        if g!=pg.g(v):self.forbid(gate(s0),event(t0,y,g))
                    for e in X:
                        if e[1]==v and e!=pg.x(v,i):self.forbid(gate(s0),event(t0,y,e))
            C={chosen(s,y,c0) for y in self.blocks if not bit(y,j)}
            for y in self.blocks:
                if bit(y,j):
                    b=chosen(t,y,c1)
                    self.extra[b].update(C)
                    self.cross[b].update(C)
        # One probe per first-endpoint choice, shared over all its tests.
        for b in sorted(self.cross):
            z=mark(b)
            self.events.append(z)
            self.before[z]={b}
            self.read[z]=self.gates|{b}
            for c in self.cross[b]:self.forbid(z,c)
        E=set(self.events)
        assert len(E)==len(self.events)
        for e in E:assert self.before[e]|self.excl[e]|self.extra[e]|self.read.get(e,set())<=E

    def views(self,e,F):
        return (F&self.read[e] if e in self.read else F,F&self.extra[e])

    def focus(self,F):
        # With choices on both sides the larger outer vertex has priority.
        selected=[e for e in F if e[0]=='x']
        if not selected:return None
        t=max(e[1] for e in selected)
        y=next(e[2] for e in selected if e[1]==t)
        return y,frozenset(old(e) for e in F if e[0] in ('g','x','p') and e[1:3]==(t,y))

    def strict(self,F):
        z=self.focus(F)
        return ('+',) if z is None else (z[0],self.base.basic(z[1]))

    def step(self,F,q,e):
        if e[0]!='x':return q
        if q==2:return 0
        ts=sorted(h[1] for h in F if h[0]=='G')
        if len(ts)==2:
            t,s=ts
            j=self.edges[t,s][0]
            if e[1]==s:return 1-bit(e[2],j)
            return int(bit(e[2],j) and bool(F&self.cross[e]))
        t,y=e[1:3]
        gates=sorted(h[3] for h in F if h[0]=='g')
        edge=self.base.pairs[tuple(gates[:2])]
        if edge in self.base.kind:
            _,i,j=self.base.edges[edge]
            a,b,c,d=pg.four(*edge,i,j)
            return int(old(e)==d or (old(e)==b and event(t,y,c) not in F))
        ctrl,slots=pg.within(edge,self.base.edges[edge])
        return int(old(e)==ctrl[0] or
                   (any(old(e)==a for a,b in slots) and event(t,y,ctrl[0]) in F))


def carry(net,L):
    """Test arbitrary choices of two different collisions across the bit cut."""
    hits=0
    def seq(e):return gate(e[1]),local(*e[1:4]),e
    def pair(a,b,tail):
        x,y=frozenset(seq(a)),frozenset(seq(b))
        for e in seq(tail):
            assert e in L[x]&L[y] and net.views(e,x)[1]==net.views(e,y)[1]
            x,y=x|{e},y|{e}
        return x,y
    for (t,s),(j,c0,c1) in net.edges.items():
        left=[z for z in net.blocks if not bit(z,j)]
        right=[z for z in net.blocks if bit(z,j)]
        for aa,bb,cc,dd in product(left,right,left,right):
            a,b=chosen(t,aa,c0),chosen(t,bb,c1)
            c,d=chosen(s,cc,c0),chosen(s,dd,c1)
            U,V=pair(a,b,d)
            W,T=pair(a,b,c)
            W2,U2=pair(c,d,a)
            assert W==W2 and U==U2
            z=mark(b)
            assert z in L[V] and z not in L[T]
            assert net.views(z,V)[0]==net.views(z,T)[0]
            one=frozenset((*seq(b),gate(s)))
            assert z in L[one] and gate(s) in L[frozenset(seq(b))|{z}]
            hits+=1
    return hits


def ordinary(net,L):
    images=defaultdict(set)
    todo=deque([(frozenset(),2)])
    while todo:
        F,q=todo.popleft()
        if q in images[F]:continue
        images[F].add(q)
        for e in L[F]:todo.append((F|{e},net.step(F,q,e)))
    assert set(images)==set(L)
    fixed={F:net.strict(F) for F in L}
    assert len(set(fixed.values()))==len(net.blocks)*net.base.groups*net.base.k+1
    assert set().union(*images.values())=={0,1,2}
    assert max(map(len,images.values()))<=2
    for e in net.events:
        G,U={},{}
        for F,out in L.items():
            if e in F:continue
            view,key=net.views(e,F)
            insert(G,(fixed[F],view),e in out)
            if e in out:insert(U,(fixed[F],key),fixed[F|{e}])
            for q in images[F]:
                insert(G,(q,view),e in out)
                if e in out:insert(U,(q,key),net.step(F,q,e))
    return Counter(map(len,images.values()))


def small():
    base=pg.Hyper(1,3,2,3,{(0,1,2):('W',0,((1,0),(2,0)))})
    x,y=(0,(0,0)),(2,(0,2))
    # Three edges and two different cut bits. One probe really is shared.
    B=Blocks(base,2,4,{(0,1):(0,x,y),(0,2):(1,x,y),(2,3):(0,y,x)})
    L,stats=pg.dag(B)
    assert any(len({c[1] for c in targets})>1 for targets in B.cross.values())
    witnesses=carry(B,L)
    widths=ordinary(B,L)
    print('Blocks: two bits, four outer vertices, events/early probes, components/classes/words/squares/depth',
          len(B.events),len(B.cross),stats,'witnesses',witnesses,'widths',sorted(widths.items()))


def joint():
    A=ps.PrimeSurplus(4,2)
    L,_=pg.dag(A)
    q,z,cross,lab,count=pj.inputs(A,L)
    pat=((1,0),(2,0),(3,0))
    base=pg.Hyper(2,4,2,5,{(0,1,2,3):('W',0,pat),(1,4):lab})
    one=(0,lab[1])
    two=(4,lab[2])
    B=Blocks(base,1,2,{(0,1):(0,one,two)})
    LB,stats=pg.dag(B)
    assert carry(B,LB)==1
    widths=ordinary(B,LB)
    print('Blocks mixed restriction: events/components/classes/words/squares/depth',
          len(B.events),stats,'contacts',count,'widths',sorted(widths.items()),flush=True)
    def code(X,F):
        foc=B.focus(F)
        if foc is None:return 'O',X
        y,f=foc
        role=base.role(f)
        if role[0]=='first':return y,z[role[1]][X]
        if role[0]=='cross':return y,('c',cross[role[2]][X])
        _,(_,_,p),reset,chosen=role
        reps=set(range(4))-{i for i,j in p}
        known=frozenset(q[X][i] for i in reps)
        diff=frozenset(q[X][i] for i in chosen)-known
        return y,('d',X,known,frozenset() if reset else diff)
    # Reduce full-view guard keys with no dependence on the other side.
    seen={F:{X:code(X,F) for X in L} for F in LB}
    for side,(net,localL,other) in enumerate(((A,L,LB),(B,LB,L))):
        ng=nu=0
        for e in net.events:
            G,U={},{}
            for f,out in localL.items():
                if e in f:continue
                guard,write=net.views(e,f)
                check=e in net.read
                if not check:
                    assert guard==f
                    if e not in out:continue
                for g in other:
                    X,F=(f,g) if side==0 else (g,f)
                    c=seen[F][X]
                    if check:insert(G,(c,guard),e in out)
                    if e in out:
                        t=seen[F][X|{e}] if side==0 else seen[F|{e}][X]
                        insert(U,(c,write),t)
            ng+=len(G)
            nu+=len(U)
        print('Blocks joint side',side,'restricted guards/all update keys',ng,nu)
    print('Blocks joint configurations',len(L)*len(LB))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    small()
    joint()


if __name__=='__main__':check()
