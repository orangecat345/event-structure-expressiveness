"""Minimum-price machines with small or large order memory.
The update reads only code and axis-labelled action. Graph cuts are test oracles.
"""
from itertools import product
from collections import deque,defaultdict,Counter
from functools import lru_cache
from math import prod
import json
from cycle import Core,report,E,START,missing,mixed,need,extensions

@lru_cache(None)
def core(J,orient):
    if orient is None:
        choices=[Core(J,o)for o in range(3)]
        return max(choices,key=lambda c:len(c.exceptional))
    return Core(J,orient)

FIRE=(8,9,10,11)
def run_core(c,word):
    t=c.init
    for a in word:t=c.delta[t][a]
    return t
def split(c):
    # Find two paths through the same set of occurrences.
    queue=deque([((0,255),run_core(c,FIRE),FIRE)])
    paths=defaultdict(dict)
    while queue:
        x,s,w=queue.popleft()
        if s in paths[x]:continue
        paths[x][s]=w
        if len(paths[x])==2:
            a,b=paths[x].values()
            need(sorted(a)==sorted(b),'paths differ in their occurrences')
            return a,b
        for a,y in E[x].items():
            if a<8:queue.append((y,c.delta[s][a],w+(a,)))
    raise ValueError('missing split')

class Scheme:
    """Use the W-to-Z bijection, or explicit functions for early admission.
    lanes of size 1 always use the unique pair. Ties of real inputs need no cut guesses.
    """
    def __init__(self,Js,large=True,orient=None):
        self.q=q=len(Js)
        self.c=[core(J,None if orient is None else orient[i])for i,J in enumerate(Js)]
        self.init=tuple(c.init for c in self.c)
        self.splits=[split(c)for c in self.c]
        self.flex=A=[i for i,c in enumerate(self.c)if c.exceptional]if large and q>1 else []
        self.ordinary=[i for i in range(q)if i not in A]
        self.lanes={i:self.c[i].exceptional[0]for i in A}
        self.z={};self.w={};self.prefix={};self.positions={}
        for i in A:
            c=self.c[i];lane=self.lanes[i];b=c.branches[lane]
            inv={z:w for w,z in b['link'].items()}
            self.z[i]=b['Z'];self.w[i]=tuple(inv[z]for z in b['Z'])
            self.prefix[i]=FIRE+tuple(a for a in range(8)if a//2!=missing(lane))
            positions={run_core(c,self.prefix[i][:4+j]):j for j in range(6)}
            need(len(positions)==6 and not set(positions)&set(self.w[i]+self.z[i]),'bad phase carrier')
            self.positions[i]=positions
        if len(A)==1:
            o=self.ordinary[0];c=self.c[o]
            self.solo={run_core(c,FIRE[:j]):j for j in range(5)}
            need(len(self.solo)==5,'short auxiliary path')
            for w in self.splits[o]:
                need(len(w)>4 and run_core(c,w[:5])not in self.solo,'sixth observation')
        self.width=6**len(A)*2**len(self.ordinary)
    def select(self,i,early,t):
        """Index of W (early, two pending) or Z (late, one pending).
        Only *other* local tags are inspected.
        """
        A=self.flex
        if i not in A:return 0
        if len(A)==1:return self.solo.get(t[self.ordinary[0]],5)
        L,R=A[-2:]
        if i not in (L,R):return self.positions[R].get(t[R],0)
        j=L if i==R else R
        v=t[j]
        if v in self.z[j]or v in self.w[j]:
            left=v in self.w[j]
            k=(self.w[j]if left else self.z[j]).index(v)
            return (k+early+(2*left if i==R else 1))%6
        return self.positions[j].get(v,0)
    def update(self,t,i,a):
        c=self.c[i];s=t[i]
        if a in c.delta[s]:new=c.delta[s][a]
        elif a>=8:
            lane=a-8;d=c.branches[lane]
            need(s in (d['one'],d['two']),'illegal early T')
            early=int(s==d['two'])
            if i in self.flex and lane==self.lanes[i]:
                new=(self.w if early else self.z)[i][self.select(i,early,t)]
            else:new=d['W'][0]if early else d['link'][d['W'][0]]
        else:
            lane=missing(a//2)
            need(lane in c.branches and s in c.branches[lane]['Z'],'no final return')
            new=42+(1<<lane)
        return t[:i]+(new,)+t[i+1:]
    def step(self,X,t,i,a):
        x=X[i];y=E[x][a];v=self.update(t,i,a)
        need(report(y,self.c[i].J)==self.c[i].out[v[i]],'wrong readout')
        return X[:i]+(y,)+X[i+1:],v
    def paths(self,target):
        """Construct a first-window history for each desired tag vector."""
        A=self.flex;todo=defaultdict(list);word=[]
        def write(i,seq):word.extend((i,a)for a in seq)
        def act(i,early):
            a=self.lanes[i]
            write(i,(()if early else (2*missing(a),))+(8+a,))
        def finish(i):write(i,(2*missing(self.lanes[i]),))
        def stage(i,l,r):
            for k in range(l,r+1):
                if k>l:write(i,(self.prefix[i][k-1],))
                for j in todo.get((i,k),[]):act(j,0)
        if len(A)==1:
            i=A[0];j=self.ordinary[0];s=self.splits[j][target[j]]
            write(i,self.prefix[i]);k=target[i]
            write(j,s[:k]);act(i,0);write(j,s[k:])
        if len(A)>=2:
            L,R=A[-2:];offset=(target[R]-target[L])%6
            for i in A[:-2]:
                write(i,self.prefix[i])
                todo[R,4+target[i]].append(i)
            if offset<4:
                first,second=L,R
                early1,early2=divmod(offset,2)
            else:
                first,second=R,L
                early1,early2=0,5-offset
            write(first,FIRE);stage(first,4,10)
            k=4+target[first];write(second,FIRE);stage(second,4,k)
            act(first,early1)
            # The position k is visited only once, including k = 4.
            for r in range(k+1,11):
                write(second,(self.prefix[second][r-1],))
                for j in todo.get((second,r),[]):act(j,0)
            act(second,early2)
            if early1:finish(first)
            if early2:finish(second)
        for i in self.ordinary:
            if len(A)==1 and i==self.ordinary[0]:continue
            write(i,self.splits[i][target[i]])
        return word

def witness(g):
    keys=tuple(6 if i in g.flex else 2 for i in range(g.q))
    found=set();events=set();cuts=set()
    for target in product(*(range(k)for k in keys)):
        x=(START,)*g.q;t=g.init
        w=g.paths(target)
        for i,a in w:x,t=g.step(x,t,i,a)
        for i in range(g.q):
            need(sum(j==i and a==11 for j,a in w)==1,'not first window')
            if i in g.flex:
                need(t[i]==g.z[i][target[i]]and x[i]==mixed(g.lanes[i],2),'bad index')
        found.add(t);events.add(tuple(sorted(w)));cuts.add(x)
    need(len(cuts)==len(events)==1 and len(found)==g.width,'not an order-only witness')
    return dict(width=len(found),cuts=next(iter(cuts)),occurrences=len(next(iter(events))),
                flex=g.flex)
def exhaustive(g):
    x=(START,)*g.q
    seen={(x,g.init)};todo=deque(seen);count=0
    while todo:
        X,t=todo.popleft()
        for i,x in enumerate(X):
            for a in E[x]:
                pair=g.step(X,t,i,a);count+=1
                if pair not in seen:seen.add(pair);todo.append(pair)
    freq=Counter(Counter(X for X,t in seen).values())
    need(max(freq)==g.width and sum(freq.values())==272**g.q,'physical coverage')
    states=len({t for X,t in seen})
    need(states==prod(c.n for c in g.c),'wrong state count')
    return dict(histogram=sorted(freq.items()),pairs=len(seen),edges=count,states=states)
def audit():
    return dict(single=[exhaustive(Scheme([J]))for J in range(8)],
                pairs=[exhaustive(Scheme([0,0],large=v))for v in (False,True)],
                tests=[witness(Scheme(Js))for Js in ([0,7],[7,4],[0,1,2],[1,2,3,4],
                        [7,7,7],[7,7,0],[6,7,3],[0]*5)])
if __name__=='__main__':print(json.dumps(audit(),indent=2))
