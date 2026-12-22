"""Compress the blocks into independent occurrences.

The small outer graphs test local rules. A separate complete, two-label
instance and the accounting check exercise the forcing and counting steps.
"""
from itertools import combinations, product
from collections import Counter, defaultdict, deque
from static_net import System,H
from lift import insert,match
import prime_grouped as pg
import prime_surplus as ps
import prime_joint as pj
from bits import old,event,gate,bit,local


def signal(t,j):return ('d',t,j)
def ask(t,j):return ('P',t,j)
def start(t):return ('h',t)


def decode(label):
    if len(label)==3:
        j,a,b=label
        return j,j,a,b
    return label


def compatible(a,b):
    return a is None or b is None or a[0]!=b[0] or a[1]==b[1]


def parity(F):
    mask=0
    for e in F:
        if e[0]=='d':mask^=1<<e[2]
    return mask


class Parity(System):
    def __init__(self,base,p,copies,n,edges):
        self.base=base
        self.p=p
        self.n=n
        self.copies=copies
        self.edges=edges
        self.events=[gate(t) for t in range(n)]
        self.gates=set(self.events)
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        self.extra=defaultdict(set)
        self.read={}
        self.cross=defaultdict(set)
        assert all(0<=t<s<n for t,s in edges)
        assert not any(all(a in edges for a in combinations(y,2)) for y in combinations(range(n),3))
        V=[e for e in base.events if e[0]=='g']
        X=[e for e in base.events if e[0]=='x']
        for t,s in combinations(range(n),2):
            if (t,s) not in edges:self.forbid(gate(t),gate(s))
        for t in range(n):
            h=start(t)
            self.events.append(h)
            self.before[h]={gate(t)}
            self.read[h]=set(self.gates)
            for v in self.gates-{gate(t)}:self.forbid(h,v)
            for j in range(p):
                d=signal(t,j)
                self.events.append(d)
                self.before[d]={gate(t)}
                self.extra[d].update(self.gates)
            for y in range(copies):
                def new(e):return h if e==H else event(t,y,e)
                for e in base.events:
                    if e==H:continue
                    a=new(e)
                    self.events.append(a)
                    self.before[a]={new(f) for f in base.before[e]}
                    for f in base.excl[e]:self.forbid(a,new(f))
                    if e[0]=='g':self.before[a].add(gate(t))
                    if e[0]=='x':
                        self.extra[a].update(self.gates)
                        self.extra[a].update(new(f) for f in V)
                        self.extra[a].update(new(f) for f in base.extra[e])
                    if e in base.read:self.read[a]={new(f) for f in base.read[e]}
                for z in range(y):
                    for v,w in product(V,repeat=2):self.forbid(new(v),event(t,z,w))
        for (t,s),label in edges.items():
            j,k,a,b=decode(label)
            assert 0<=j<p and 0<=k<p and compatible(a,b)
            allowed={c for c in (a,b) if c is not None}
            sites={(y,v) for y,v,i in allowed}
            assert all(0<=y<copies and pg.x(v,i) in X for y,v,i in allowed)
            for u,v in ((t,s),(s,t)):
                for y in range(copies):
                    for g in V:
                        if (y,g[1]) not in sites:self.forbid(gate(v),event(u,y,g))
                    for x in X:
                        if (y,x[1]) in sites and (y,*x[1:]) not in allowed:
                            self.forbid(gate(v),event(u,y,x))
        self.attach()
        E=set(self.events)
        assert len(E)==len(self.events)
        for e in E:assert self.before[e]|self.excl[e]|self.extra[e]|self.read.get(e,set())<=E

    def attach(self):
        for (t,s),label in self.edges.items():
            j,k,_,_=decode(label)
            self.extra[signal(t,j)].add(signal(s,k))
            self.cross[t,j].add(signal(s,k))
        for (t,j),targets in sorted(self.cross.items()):
            z=ask(t,j)
            self.events.append(z)
            self.before[z]={signal(t,j)}
            ks={j}|{e[2] for e in targets}
            self.read[z]=self.gates|{signal(t,i) for i in ks}
            for c in targets:self.forbid(z,c)

    def views(self,e,F):
        return (F&self.read[e] if e in self.read else F,F&self.extra[e])

    def selected(self,F):
        return sorted(e for e in F if e[0]=='x')

    def portion(self,F,e):
        return frozenset(old(v) for v in F if v[0] in ('g','x','p') and v[1:3]==e[1:3])

    def strict(self,F):
        xs=self.selected(F)
        if not xs:inner=('+',)
        elif xs[0][1]==xs[-1][1]:
            inner=self.base.basic(self.portion(F,xs[0]))
        else:
            assert len(xs)==2
            inner=min(self.base.basic(self.portion(F,e)) for e in xs)
        return parity(F),inner

    def step(self,F,q,e):
        ts=sorted(h[1] for h in F if h[0]=='G')
        if e[0]=='d' and len(ts)==2:
            t,s=ts
            j,k,_,_=decode(self.edges[t,s])
            if e==signal(s,k):return 1
            if e==signal(t,j):return int(signal(s,k) in F)
        if e[0]!='x':return q
        if len(ts)==2:return 0 if q==2 else q
        if q==2:return 0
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
    """Check collision transport for arbitrary strings at the two endpoints."""
    hits=0
    def seq(t,z,name):
        out=[gate(t)]+[signal(t,i) for i in range(net.p) if bit(z,i)]
        if name is not None:
            y,v,i=name
            out.extend([local(t,y,v),event(t,y,pg.x(v,i))])
        return out
    def pair(a,b,tail):
        x,y=frozenset(a),frozenset(b)
        for e in tail:
            assert e in L[x]&L[y] and net.views(e,x)[1]==net.views(e,y)[1]
            x,y=x|{e},y|{e}
        return x,y
    for (t,s),label in net.edges.items():
        j,k,c0,c1=decode(label)
        def side(i,b):return [z for z in range(1<<net.p) if bit(z,i)==b]
        for aa,bb,cc,dd in product(side(j,0),side(j,1),side(k,1),side(k,0)):
            a,b=seq(t,aa,c0),seq(t,bb,c1)
            c,d=seq(s,cc,c1),seq(s,dd,c0)
            U,V=pair(a,b,d)
            W,T=pair(a,b,c)
            W2,U2=pair(c,d,a)
            assert W==W2 and U==U2
            z=ask(t,j)
            assert z in L[V] and z not in L[T]
            assert net.views(z,V)[0]==net.views(z,T)[0]
            assert z in L[frozenset(b)] and gate(s) in L[frozenset(b)|{z}]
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
    assert len(set(fixed.values()))==(1<<net.p)*(net.base.groups*net.base.k+1)
    assert set().union(*images.values())=={0,1,2}
    assert max(map(len,images.values()))<=2
    for e in net.events:
        G,U={},{}
        for F,out in L.items():
            if e in F:continue
            view,key=net.views(e,F)
            if e in net.read:insert(G,(fixed[F],view),e in out)
            else:assert view==F
            if e in out:insert(U,(fixed[F],key),fixed[F|{e}])
            for q in images[F]:
                if e in net.read:insert(G,(q,view),e in out)
                if e in out:insert(U,(q,key),net.step(F,q,e))
    return Counter(map(len,images.values()))

def small(mixed=False):
    base=pg.Hyper(1,3,2,3,{(0,1,2):('W',0,((1,0),(2,0)))})
    a,b,c=(0,0,(0,0)),(1,2,(0,2)),(0,0,(0,2))
    edges={(0,1):(0,a,b),(0,2):(0,a,c),(1,3):(1,None,b),(2,3):(1,None,None)}
    if mixed:
        edges[0,2]=(0,1,a,c)
        edges[1,3]=(1,0,None,b)
    net=Parity(base,2,2,4,edges)
    L,stats=pg.dag(net)
    assert any(len(targets)>1 for targets in net.cross.values())
    assert all(e in set().union(*L.values()) for e in net.events)
    witnesses=carry(net,L)
    widths=ordinary(net,L)
    print('Parity mixed optional signals: events/early probes, components/classes/words/squares/depth',
          len(net.events),len(net.cross),stats,'witnesses',witnesses,'widths',sorted(widths.items()),flush=True)


def joint(mixed=False):
    A=ps.PrimeSurplus(4,2)
    L,_=pg.dag(A)
    q,z,cross,lab,count=pj.inputs(A,L)
    pat=((1,0),(2,0),(3,0))
    base=pg.Hyper(2,4,2,5,{(0,1,2,3):('W',0,pat),(1,4):lab})
    one=(0,1,lab[1])
    two=(0,1,lab[2])
    B=Parity(base,2 if mixed else 1,1,2,{(0,1):(0,int(mixed),one,two)})
    LB,stats=pg.dag(B)
    assert carry(B,LB)==(16 if mixed else 1)
    widths=ordinary(B,LB)
    verify_joint(A,L,q,z,cross,lab,count,B,LB,stats,widths)


def verify_joint(A,L,q,z,cross,lab,count,B,LB,stats,widths):
    base=B.base
    pairs=match(z[lab[1]],z[lab[2]])
    joined={x:frozenset((x,)) for x in L}
    for x,y in pairs:
        assert len(joined[x])==len(joined[y])==1 and x!=y
        joined[x]=joined[y]=frozenset((x,y))
    print('Parity contact restriction: events/components/classes/words/squares/depth',
          len(B.events),stats,'collapsed pairs',count,'widths',sorted(widths.items()),flush=True)
    def inner(X,F):
        xs=B.selected(F)
        if not xs:return 'O',X
        if xs[0][1]!=xs[-1][1]:return 'terminal',joined[X]
        role=base.role(B.portion(F,xs[0]))
        if role[0]=='first':return z[role[1]][X]
        if role[0]=='cross':return 'c',cross[role[2]][X]
        _,(_,_,p),reset,chosen=role
        reps=set(range(4))-{i for i,j in p}
        known=frozenset(q[X][i] for i in reps)
        diff=frozenset(q[X][i] for i in chosen)-known
        return 'd',X,known,frozenset() if reset else diff
    # Full-view guards are immediate. Check every restricted guard and every write.
    seen={F:{X:(parity(F),inner(X,F)) for X in L} for F in LB}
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
                        h=seen[F][X|{e}] if side==0 else seen[F|{e}][X]
                        insert(U,(c,write),h)
            ng+=len(G)
            nu+=len(U)
        print('Parity joint side',side,'restricted guards/all update keys',ng,nu)
    print('Parity joint configurations',len(L)*len(LB))


def bare():
    # With no inner columns only a bit index is needed for a label.
    from static_net import step,test_graph
    graph=step((2,{(0,1):0},1))
    test_graph(graph)
    n,edges,p=graph
    base=pg.Hyper(0,3,2,0,{})
    B=Parity(base,p,1,n,{e:(j,None,None) for e,j in edges.items()})
    L,stats=pg.dag(B)
    assert len({B.strict(F) for F in L})==4
    print('Parity signals only, complete two-label graph, events/component data/witnesses/widths',
          len(B.events),stats,carry(B,L),sorted(ordinary(B,L).items()))


def accounting():
    # Enumerate all possible uses of a single code for three words, two
    # replicas and two inner vertices. Value 2 means no use in this cell.
    valid=0
    kinds=Counter()
    for cells in product(range(3),repeat=6):
        places=[(w,r,cells[2*w+r]) for w,r in product(range(3),range(2))
                if cells[2*w+r]!=2]
        if any(w!=u and (r!=s or v==y) for (w,r,v),(u,s,y) in combinations(places,2)):
            continue
        shared=len({w for w,r,v in places})>1
        assigned=[v if shared else r for w,r,v in places]
        assert len(set(assigned))==len(places)<=2
        valid+=1
        kinds[len(places),shared]+=1
    assert kinds[2,True] and kinds[2,False]
    print('Parity accounting: valid uses of one code',valid,'of',3**6,sorted(kinds.items()))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    accounting()
    bare()
    small()
    joint()


if __name__=='__main__':check()
