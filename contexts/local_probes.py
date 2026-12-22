"""Raw single-gate tests with just two codes when order may be retained.

The lower bound for arbitrary sizes is in local_probes.md. This file
checks both tables and the read interfaces on finite instances.
"""
from collections import Counter, defaultdict
from itertools import combinations
from static_net import H, g, four, System, enumerate_words
from lift import insert
import prime_grouped as pg
import prime_joint as pj
import prime_surplus as ps
import projection as pr


def head(t):return ('h',t)


class Local(System):
    """Replace one global observation by one observation at each gate."""
    def __init__(self,base):
        self.base=base
        self.bundle=False
        self.grouped=isinstance(base,pg.Hyper)
        assert self.grouped or isinstance(base,pr.Projection)
        self.gates=frozenset(e for e in base.events if e[0]=='g')
        self.probes=frozenset(e for e in base.events if e[0]=='p')
        self.heads=frozenset(head(t) for _,t in self.gates)
        self.events=[e for e in base.events if e!=H]+sorted(self.heads)
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        for e in self.events:
            if e[0]=='h':
                h=g(e[1])
                self.before[e].add(h)
                for f in self.gates-{h}:self.forbid(e,f)
                for a in self.events:
                    if a[0]=='x' and a[1]==e[1]:self.forbid(e,a)
            else:
                self.before[e].update(base.before[e])
                for f in base.excl[e]-{H}:self.forbid(e,f)
        self.edges=base.edges
        self.rules={}
        for edge,label in base.edges.items():
            if not self.grouped or label[0]=='B':
                a,b,c,e=four(*edge,*(label[1:] if self.grouped else label))
                rule='cross',b,c,e
            else:
                (d,_),pairs=pg.within(edge,label)
                rule='within',d,{a for a,b in pairs}
            for t,u in combinations(edge,2):insert(self.rules,(t,u),rule)

    def views(self,e,F):
        if e[0]=='h':return F&self.gates,frozenset()
        if e[0] in ('g','x'):
            return F,self.base.views(e,F-self.heads)[1]
        return self.base.views(e,F-self.heads)

    def role(self,F):return self.base.role(F-self.heads)

    def basic(self,F):
        if self.grouped:return self.base.basic(F-self.heads)
        a,*v=self.role(F)
        if a=='root':return self.base.n
        if a=='start':return v[0]
        return v[int(a in ('U','T'))]

    def step(self,F,q,e):
        if e[0]!='x':return q
        active=sorted(t for _,t in F&self.gates)
        if len(active)<2:return 0
        rule=self.rules[tuple(active[:2])]
        if rule[0]=='cross':
            _,b,c,d=rule
            return int(not q and (e==d or (e==b and c not in F)))
        _,ctrl,A=rule
        return int((e==ctrl and not q) or (e in A and ctrl in F))


def verify(net,L,initial=1):
    """Use separate deterministic guard and write dictionaries per event."""
    images=defaultdict(set)
    images[frozenset()].add(initial)
    for F in sorted(L,key=len):
        assert images[F] and images[F]<={0,1}
        for q in images[F]:
            for e in L[F]:
                images[F|{e}].add(net.step(F,q,e))
    assert set(images)==set(L)
    assert max(map(len,images.values()))==2
    strict={F:net.basic(F) for F in L}
    keys=[0,0]
    for e in net.events:
        g,u,v,w={},{},{},{}
        for F,out in L.items():
            if e in F:continue
            gv,uv=net.views(e,F)
            insert(g,(strict[F],gv),e in out)
            if e in out:insert(u,(strict[F],uv),strict[F|{e}])
            for q in images[F]:
                insert(v,(q,gv),e in out)
                if e in out:insert(w,(q,uv),net.step(F,q,e))
        keys[0]+=len(g)+len(u)
        keys[1]+=len(v)+len(w)
    return len(set(strict.values())),sorted(Counter(map(len,images.values())).items()),keys


def mixed():
    A=ps.PrimeSurplus(4,2)
    LA,_=pg.dag(A)
    q,z,cross,lab,count=pj.inputs(A,LA)
    edges={(0,1,2,3):('W',0,((1,0),(2,0),(3,0))),
           (1,4):lab,(4,5,6,7):('W',1,((1,0),(2,0),(3,0)))}
    return Local(pg.Hyper(2,4,2,8,edges)),(A,LA,q,z,cross,count)


def check():
    # Complete single-label ordinary and grouped tests.
    simple=Local(pr.Projection(2,2,{(0,1):(0,1)}))
    L,stats=pg.dag(simple)
    pr.wire(simple,enumerate_words(simple))
    results=verify(simple,L)
    assert results[0]==3
    print('Local two-column test: events,net,codes,widths,keys',len(simple.events),stats,*results)
    one=Local(pg.Hyper(1,4,2,4,{(0,1,2,3):('W',0,((1,0),(2,0),(3,0)))}))
    L,stats=pg.dag(one)
    pg.check_wires(one,L)
    # This instance has no cross edge, so a second case checks the mixed update.
    results=verify(one,L)
    assert results[0]==3
    print('Local one-group test: events,net,codes,widths,keys',len(one.events),stats,*results)
    C,(A,LA,q,z,cross,count)=mixed()
    LC,stats=pg.dag(C)
    pg.check_wires(C,LC)
    results=verify(C,LC)
    assert results[0]==5
    print('Local mixed restriction: events,net,codes,widths,keys',len(C.events),stats,*results)
    pj.verify(A,LA,C,LC,q,z,cross)
    print('Local probes with prime surplus: contacts,configuration pairs',count,len(LA)*len(LC))
    total=0
    for r,k in [(3,2),(4,3),(5,3),(5,4)]:
        for pattern in pg.patterns(r,k-1):
            size=len(pattern)+1
            edges={tuple(range(size)):('W',0,pattern),(0,size):('B',(0,0),(1,1))}
            net=Local(pg.Hyper(2,r,k,size+1,edges))
            L,_=pg.dag(net)
            pg.check_wires(net,L)
            assert verify(net,L)[0]==2*k+1
            total+=1
    print('Local mixed patterns',total)


if __name__=='__main__':check()
