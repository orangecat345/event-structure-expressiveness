"""Two levels of gates for exact grouped testing with a small number of events."""
from collections import defaultdict,deque,Counter
from itertools import combinations,product
from math import comb
from static_net import System,H
from grouped import stirling,patterns
from lift import insert
import prime_grouped as pg
import prime_surplus as ps
import prime_joint as pj


def outer(t):return ('G',t)
def local(t,u,v):return ('g',t,u,v)
def select(t,p):return ('x',t,*p)
def edge_probe(t,s):return ('P',t,s)


class Layered(System):
    def __init__(self,G,r,k,n,m,inside,across):
        """G groups, r labels each, k images, n outer and m inner vertices."""
        assert G>=2 and r>k>=2
        self.groups,self.r,self.k=G,r,k
        self.n,self.m=n,m
        self.events=[H]
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        self.read={H:set()}
        self.extra=defaultdict(set)
        self.pairs={}
        self.inner={}
        self.outer={}
        self.across=across
        gates={outer(t) for t in range(n)}
        for t,u in combinations(range(n),2):
            if (t,u) not in across:self.forbid(outer(t),outer(u))
        assert all(not all(e in across for e in combinations(z,2))
                   for z in combinations(range(n),3))
        for t in range(n):
            self.events.append(outer(t))
            for u in range(G):
                for a,b in combinations(range(m),2):
                    if not any({a,b}<=set(e) for e in inside):
                        self.forbid(local(t,u,a),local(t,u,b))
                group={local(t,u,v) for v in range(m)}
                for v in range(m):
                    h=local(t,u,v)
                    self.events.append(h)
                    self.before[h].add(outer(t))
                    for prev in range(u):
                        for w in range(m):self.forbid(h,local(t,prev,w))
                    row=[select(t,(u,v,i)) for i in range(r)]
                    self.events.extend(row)
                    for e in row:
                        self.before[e].add(h)
                        self.forbid(e,H)
                        self.extra[e].update(group|gates)
                    for a,b in combinations(row,2):self.forbid(a,b)
                for edge,pat in inside.items():
                    assert len(edge)==len(pat)+1 and pat in patterns(r,k-1)
                    lab=('W',u,pat)
                    def x(v,i):return select(t,(u,v,i))
                    i,j=pat[0]
                    ctrl=x(edge[0],j),x(edge[0],i)
                    positions=[(x(v,a),x(v,b)) for v,(a,b) in zip(edge[1:],pat)]
                    p=('p',t,u,edge)
                    self.events.append(p)
                    self.inner[p]=(ctrl,positions)
                    self.read[p]={a for a,b in positions}
                    self.before[p]=self.read[p]|{ctrl[0]}
                    for a,b in positions:self.extra[a].add(ctrl[0])
                    for v,pair in zip(edge,[ctrl]+positions):
                        for w in edge:
                            if v==w:continue
                            key=t,u,min(v,w),max(v,w)
                            assert self.pairs.setdefault(key,(edge,lab,ctrl[0]))[0]==edge
                            for i in range(r):
                                if x(v,i) not in pair:self.forbid(x(v,i),local(t,u,w))
                for a,b,c in combinations(range(m),3):
                    pair=[self.pairs.get((t,u,i,j)) for i,j in ((a,b),(a,c),(b,c))]
                    assert None in pair or len(set(pair))==1
        for (t,s),(i,j) in across.items():
            assert 0<=t<s<n and 0<=i[0]<j[0]<G
            assert all(0<=v<m and 0<=b<r for a,v,b in (i,j))
            a,b=select(t,i),select(t,j)
            c,e=select(s,i),select(s,j)
            for v,w in [(t,s),(s,t)]:
                for u,h in product(range(G),range(m)):
                    if (u,h) not in (i[:2],j[:2]):
                        self.forbid(outer(w),local(v,u,h))
                    else:
                        for z in range(r):
                            if (u,h,z) not in (i,j):self.forbid(outer(w),select(v,(u,h,z)))
            p=edge_probe(t,s)
            self.events.append(p)
            self.before[p]={b,e}
            self.read[p]={b,outer(s)}
            self.extra[b].add(c)
            self.outer[p]=(a,b,c,e)
        assert len(set(self.events))==len(self.events)
        events=set(self.events)
        for e in events:
            assert (self.read.get(e,set())|self.extra[e]|self.before[e]|self.excl[e])<=events

    def views(self,e,F):
        return (F&self.read[e] if e in self.read else F,F&self.extra[e])

    def role(self,F):
        choices=sorted(e for e in F if e[0]=='x')
        if not choices:return ('O',)
        if len(choices)==1:return 'first',(choices[0][2],choices[0][4])
        a,b=choices[:2]
        if a[1]!=b[1]:
            assert len(choices)==2
            e=edge_probe(a[1],b[1])
            l,h,c,d=self.outer[e]
            role={(l,d):'U',(h,d):'V',(l,c):'W',(h,c):'T'}[a,b]
            i,j=self.across[a[1],b[1]]
            return 'cross',('B',(i[0],i[2]),(j[0],j[2])),role
        assert len({e[2] for e in choices})==1
        edge,lab,plus=self.pairs[a[1],a[2],a[3],b[3]]
        assert all(e[3] in edge for e in choices)
        return 'within',lab,plus in choices,frozenset(e[4] for e in choices)

    basic=pg.Hyper.basic

    def step(self,F,q,e):
        if e[0]!='x':return q
        if q==2:return 0
        active=sorted(a[1] for a in F if a[0]=='G')
        if len(active)==2:
            a,b,c,d=self.outer[edge_probe(*active)]
            return int(e==d or (e==b and c not in F))
        assert len(active)==1
        t,u=e[1:3]
        a,b=sorted(h[3] for h in F if h[0]=='g')[:2]
        edge,lab,plus=self.pairs[t,u,a,b]
        return int(e==plus or (e in self.read['p',t,u,edge] and plus in F))


def ordinary(net,L):
    images=defaultdict(set)
    todo=deque([(frozenset(),2)])
    guards,updates={},{}
    while todo:
        F,q=todo.popleft()
        if q in images[F]:continue
        images[F].add(q)
        for e in net.events:
            if e in F:continue
            g,u=net.views(e,F)
            ok=e in L[F]
            for w in [net.basic(F),q]:insert(guards,(w,e,g),ok)
            if ok:
                Y=F|{e}
                w=net.step(F,q,e)
                insert(updates,(net.basic(F),e,u),net.basic(Y))
                insert(updates,(q,e,u),w)
                todo.append((Y,w))
    assert set(images)==set(L)
    assert set().union(*images.values())=={0,1,2}
    assert len({net.basic(F) for F in L})==net.groups*net.k+1
    assert max(map(len,images.values()))<=2
    return Counter(map(len,images.values()))


def wires(net,L):
    def slide(i,j,suffix):
        def first(e):
            _,t,u,v,_=e
            return frozenset((outer(t),local(t,u,v),e))
        F,G=first(i),first(j)
        for e in suffix:
            assert e in L[F]&L[G] and net.views(e,F)[1]==net.views(e,G)[1]
            F,G=F|{e},G|{e}
        return F,G
    for p,(a,b,c,d) in net.outer.items():
        def rest(e):return outer(e[1]),local(*e[1:4]),e
        U,V=slide(a,b,rest(d))
        W,T=slide(a,b,rest(c))
        W0,U0=slide(c,d,rest(a))
        assert U==U0 and W==W0
        assert p in L[V] and p not in L[T] and net.views(p,V)[0]==net.views(p,T)[0]
    for p,(ctrl,pairs) in net.inner.items():
        _,t,u,edge=p
        allg={local(t,u,v) for v in edge}
        def rest(e,tail):return tuple(sorted(allg-{local(*e[1:4])}))+tail
        A,B=zip(*pairs)
        for c in ctrl:
            for j,(a,b) in enumerate(pairs):slide(a,b,rest(a,(c,)+B[:j]+A[j+1:]))
        slide(*ctrl,rest(ctrl[0],B))
        V,T=(frozenset(allg|{outer(t),c}|set(A)) for c in ctrl)
        assert p in L[V] and p not in L[T] and net.views(p,V)[0]==net.views(p,T)[0]


def sample(lab):
    i,j=lab[1:]
    return Layered(2,4,2,2,4,{(0,1,2,3):((1,0),(2,0),(3,0))},
                   {(0,1):((0,0,i[1]),(1,2,j[1]))})


def arithmetic(s):
    # A finite choice of G is made in the proof. Work with bit lengths to
    # avoid creating an integer with more than 2**1000 bits.
    r=s*s
    h=r-s+2
    P=stirling(r,s-1)
    q,H,n=pg.existence(1,r,s)
    assert P==q and h==H
    assert (s-1)**(r-s+1)<=P<=(s-1)**r
    return n.bit_length(),h,2*h+2


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    A=ps.PrimeSurplus(4,2)
    L,_=pg.dag(A)
    q,z,cross,lab,count=pj.inputs(A,L)
    C=sample(lab)
    LC,stats=pg.dag(C)
    widths=ordinary(C,LC)
    wires(C,LC)
    print('Layered sample:',len(C.events),'events, components/classes/words/squares/depth',stats,
          'width frequencies',sorted(widths.items()),'contacts',count)
    assert stats==(410,1157,292528,3734,10) and widths=={1:1008,2:149}
    pj.verify(A,L,C,LC,q,z,cross)
    print('Layered joint configurations',len(LC)*len(L))
    # Two outer edges share one gate. A second inner edge through a common
    # vertex tests the union of control inputs in two different experiments.
    examples=0
    for k in (2,3):
        for pat in patterns(4,k-1):
            size=len(pat)+1
            inside={tuple(range(size)):pat,tuple(range(size-1,2*size-1)):pat}
            across={(0,1):((0,size-1,1),(1,0,0)),(0,2):((0,size,2),(1,0,0))}
            D=Layered(2,4,k,3,2*size-1,inside,across)
            LD,_=pg.dag(D)
            ordinary(D,LD)
            wires(D,LD)
            examples+=1
    print('Layered overlapping restrictions',examples,'inner bound bits/arity/depth',
          [arithmetic(s) for s in (2,3,4,5,8)])


if __name__=='__main__':check()
