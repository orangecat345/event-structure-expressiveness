"""Prime, raw-flag group tests with one control choice. Check the configuration DAG."""
from collections import defaultdict
from itertools import combinations,product
from math import comb
from static_net import System,H,g,x,four
from lift import insert
from grouped import patterns,stirling


def probe(edge):return ('p',edge)


def pair(v,u,i,j):return x(v,(u,i)),x(v,(u,j))


def within(edge,label):
    _,u,p=label
    assert len(edge)==1+len(p)
    i,j=p[0]
    return pair(edge[0],u,j,i),[pair(v,u,i,j) for v,(i,j) in zip(edge[1:],p)]


def existence(g0,r,k):
    q=comb(g0,2)*r*r+g0*stirling(r,k-1)
    h=r-k+2
    a=8*q*(2*q)**h*h*h
    n=4*(a*a+a**3+q*h)
    assert n>=2*q*h and a*a+a**3<=n//4
    return q,h,n


class Hyper(System):
    def __init__(self,groups,r,k,n,edges):
        assert r>k>=2
        self.groups,self.r,self.k=groups,r,k
        self.edges=edges
        self.events=[H]
        self.option={}
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.extra=defaultdict(set)
        self.read={}
        self.pairs={}
        self.allowed={}
        self.kind={}
        for edge,label in edges.items():
            assert tuple(sorted(set(edge)))==edge and edge[0]>=0 and edge[-1]<n
            for u,v in combinations(edge,2):
                assert (u,v) not in self.pairs
                self.pairs[u,v]=edge
            p=probe(edge)
            self.events.append(p)
            if label[0]=='B':
                _,i,j=label
                assert i[0]<j[0] and len(edge)==2
                a,b,c,e=four(*edge,i,j)
                self.before[p].update((b,e))
                self.read[p]={b,g(edge[1])}
                self.extra[b].add(c)
                choices=[(a,b),(c,e)]
                self.kind[edge]={(a,c):'W',(a,e):'U',(b,c):'T',(b,e):'V'}
            else:
                ctrl,ordinary=within(edge,label)
                assert len(ordinary)>=2 and label[2] in patterns(r,k-1)
                first={a for a,b in ordinary}
                self.before[p].update(first|{ctrl[0]})
                self.read[p]=first
                for a in first:self.extra[a].add(ctrl[0])
                choices=[ctrl]+ordinary
            for t,c in zip(edge,choices):
                self.allowed[edge,t]=set(c)
        for t,s,v in combinations(range(n),3):
            if all(z in self.pairs for z in ((t,s),(t,v),(s,v))):
                assert self.pairs[t,s]==self.pairs[s,v]==self.pairs[t,v]
        for t in range(n):
            self.events.append(g(t))
            row=[x(t,i) for i in product(range(groups),range(r))]
            self.events+=row
            for e in row:
                self.before[e].add(g(t))
                self.forbid(H,e)
            for a,b in combinations(row,2):self.forbid(a,b)
            for s in range(n):
                if t==s:continue
                edge=self.pairs.get(tuple(sorted((t,s))))
                if edge is None:
                    self.forbid(g(t),g(s))
                else:
                    for e in row:
                        if e not in self.allowed[edge,t]:self.forbid(e,g(s))
        assert len(set(self.events))==len(self.events)
        for e in self.events:assert (self.before[e]|self.excl[e])<=set(self.events)

    def views(self,e,F):
        gv=F if e not in self.read else F&self.read[e]
        if e==H:gv=frozenset()
        uv=frozenset(z for z in F if z[0]=='g' or z in self.extra[e]) if e[0]=='x' else frozenset()
        return gv,uv

    def role(self,F):
        selected=sorted(e for e in F if e[0]=='x')
        if not selected:return ('O',)
        if len(selected)==1:return 'first',selected[0][2]
        edge=self.pairs[selected[0][1],selected[1][1]]
        assert all(e[1] in edge for e in selected)
        if edge in self.kind:
            return 'cross',self.edges[edge],self.kind[edge][tuple(selected)]
        label=self.edges[edge]
        ctrl,_=within(edge,label)
        return 'within',label,ctrl[0] in selected,frozenset(e[2][1] for e in selected)

    def basic(self,F):
        role=self.role(F)
        if role[0]=='O':return ('+',)
        def col(t):return t[0],t[1]%self.k
        if role[0]=='first':return col(role[1])
        if role[0]=='cross':
            _,i,j=role[1]
            return col(i) if role[2] in ('V','W') else col(j)
        _,(_,u,pattern),reset,chosen=role
        reps=set(range(self.r))-{i for i,j in pattern}
        missing=min(set(range(self.k))-{i%self.k for i in reps})
        hit=not reset and any(i%self.k==missing for i in chosen)
        return u,missing if hit else (missing+1)%self.k


def dag(net):
    """All enabled steps and two-event squares. Counts words without listing permutations."""
    paths=list(net.processes())
    starts=defaultdict(set)
    need=defaultdict(set)
    block=defaultdict(set)
    for t,P in enumerate(paths):
        for w in P:
            for e in w:starts[e].add(t)
        if len(P[0])==2:
            a,b=P[0]
            need[b].add(a)
        elif len(P)>1:
            (a,),(b,)=P
            block[a].add(b)
            block[b].add(a)
    assert set(starts)==set(net.events)
    empty=frozenset()
    L={}
    counts={empty:1}
    todo=[empty]
    for F in todo:
        out=net.ready(F)
        assert out=={e for e in net.events if e not in F and need[e]<=F and not block[e]&F}
        L[F]=out
        for e in out:
            S=F|{e}
            if S not in counts:
                todo.append(S)
                counts[S]=0
            counts[S]+=counts[F]
    squares=0
    for F,out in L.items():
        for a,b in combinations(out,2):
            ok=not starts[a]&starts[b]
            assert ok==(a in L[F|{b}])==(b in L[F|{a}])
            squares+=int(ok)
    return L,(len(paths),len(L),sum(counts.values()),squares,max(map(len,L)))


def check_wires(net,L):
    for edge,label in net.edges.items():
        if label[0]=='B':continue
        ctrl,positions=within(edge,label)
        gates=frozenset(g(t) for t in edge)
        def replace(pair,others):
            a,b=pair
            h=frozenset([a,g(a[1])])
            h2=frozenset([b,g(b[1])])
            for e in sorted(gates-{g(a[1])})+list(others):
                assert e in L[h]&L[h2] and net.views(e,h)[1]==net.views(e,h2)[1]
                h,h2=h|{e},h2|{e}
        A,B=zip(*positions)
        for c in ctrl:
            for j,ab in enumerate(positions):replace(ab,(c,)+B[:j]+A[j+1:])
        replace(ctrl,B)
        l,r=(gates|{c}|set(A) for c in ctrl)
        p=probe(edge)
        assert p in L[l] and p not in L[r] and net.views(p,l)[0]==net.views(p,r)[0]


def check_ordinary(net,L):
    G,U={},{}
    for F,out in L.items():
        q=net.basic(F)
        for e in net.events:
            if e in F:continue
            gv,uv=net.views(e,F)
            insert(G,(q,e,gv),e in out)
            if e in out:insert(U,(q,e,uv),net.basic(F|{e}))
    assert len({net.basic(F) for F in L})==net.groups*net.k+1
    check_wires(net,L)


def local(g0,r,k,n,edges):
    net=Hyper(g0,r,k,n,edges)
    L,stats=dag(net)
    check_ordinary(net,L)
    return net,L,stats


def check():
    net,L,stats=local(1,4,2,4,{(0,1,2,3):('W',0,((1,0),(2,0),(3,0)))})
    print(f'Prime grouped single label complete: {len(net.events)} events, '
          f'processes/classes/words/squares/depth={stats}, M=3')
    n=0
    for r,k in [(3,2),(4,3),(5,3),(5,4)]:
        for pattern in patterns(r,k-1):
            size=len(pattern)+1
            edges={tuple(range(size)):('W',0,pattern),(0,size):('B',(0,0),(1,1))}
            local(2,r,k,size+1,edges)
            n+=1
    for s in range(2,15):existence(s,s*s,s)
    print(f'Prime grouped mixed restrictions: {n} patterns with a shared gate, all raw keys')


if __name__=='__main__':check()
