"""Finite all-repetitions checker for the three-tape test.
Outside observer only. The actual controller never reads the positions.
"""
from collections import deque,Counter
from itertools import permutations
from probe import HERE,PUB,A,B,require,build,Machine,compare,execute,compile_cpp
import json,tempfile
from pathlib import Path
C=B[:12]
D=B[12:]
PAIRS=tuple(permutations(range(3),2))
def bit(i,j):
    return 1<<PAIRS.index((i,j))
def app(n):
    return C*n+D
def options(p):
    if p==0:return [(C[0],1),(D[0],13)]
    if p==11:return [(C[11],0)]
    if p==20:return []
    return [(B[p],p+1)]
def mark(old,i,new,m):
    # Incoming edges are pending between the final two returns of source j.
    if new==19:
        for j in range(3):
            if i!=j and 7<=old[j]<=8:m|=bit(i,j)
    if new==9:
        for j in range(3):
            if i!=j and old[j]==19:m&=~bit(j,i)
    return m
def value(m):
    f=[i for i in range(3)if all(m&bit(i,j)for j in range(3)if i!=j)]
    if not f:return 53695
    require(len(f)==1 and m.bit_count()in(2,3))
    return 71788 if m.bit_count()==3 else (71399,54049,53702)[f[0]]
def local():
    d={i:execute((0,0),B[:i])for i in range(12)}
    d.update({i:execute((0,0),D[:i-12])for i in range(13,21)})
    require(execute((0,0),C)==(0,0))
    from corner import step
    for i,p in d.items():
        for a,u in options(i):require(step(p,a)==d[u])
    return d
def monitor(machine):
    initial=((0,0,0),machine.start,0)
    graph={initial:None}
    q=deque([initial])
    phys=local()
    hist=Counter()
    edges=0
    while q:
        now=q.popleft()
        old,s,m=now
        compare(machine,[phys[i]for i in old],s)
        if old==(20,)*3:
            if s!=value(m):
                path=[]
                while graph[now]is not None:now,i,t=graph[now];path.append((i,t))
                raise AssertionError(('formula fails',s,value(m),m,list(reversed(path))))
            hist[s]+=1
        for i,p in enumerate(old):
            for a,t in options(p):
                new=old[:i]+(t,)+old[i+1:]
                u=(new,machine.step(s,i,a),mark(old,i,t,m))
                edges+=1
                if u not in graph:
                    graph[u]=now,i,t
                    q.append(u)
    return dict(vertices=len(graph),edges=edges,finals=sorted(hist.items()))
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as tmp:
        f=Path(tmp)/'w.bin'
        build(f,width=5)
        print(monitor(Machine(f)))
