"""Independently check six constructive 8-by-8 witnesses."""
from facts import *
from cases import HERE
import json

def rank(G,vertices=None):
    Q=G[0]
    base=set(Q if vertices is None else vertices)
    E={q:set()for q in base}
    for a,b in combinations(sorted(base),2):
        if apart(G,a,b):
            E[a].add(b)
            E[b].add(a)
    @lru_cache(None)
    def solve(S):
        if not S:return 0
        v=max(S,key=lambda i:len(S&E[i]))
        return max(1+solve(S&E[v]),solve(S-{v}))
    return solve(frozenset(base))

def inspect(z):
    demand(len(z)==8 and all(len(r)==8 for r in z))
    G=diagram({(i,j):z[i][j]for i,j in product(range(8),repeat=2)})
    arms=[]
    for d in range(2):
        vals=[]
        for k in range(8):
            xs=z[k]if d==0 else [row[k]for row in z]
            L=diagram({(s,):t for s,t in enumerate(xs)})
            vals.append(int(rank(L)>=3))
        demand(not vals[0],'strong root')
        a=sum(vals[x]<<j for j,x in enumerate([1,4,7,2]))
        demand(not any(vals)or (a&7)!=0)
        arms.append(a)
    return [rank(G),len(G[0]),*arms,rank(G,port(G,0)),rank(G,port(G,1))]

def check():
    demand(__debug__,'disable Python optimization for old assertions')
    examples=json.loads((HERE/'evidence'/'grids.json').read_text(encoding='ascii'))
    facts=[]
    for p,k,quiet in [(8,14,False),(6,17,False),(4,25,True),(6,24,True),(7,20,True),(8,18,True)]:
        h=inspect(examples[f'{p}-{k}'])
        demand(h[:2]==[p,k]and quiet==(h[2]==h[3]==0),h)
        facts.append(h)
    return facts

if __name__=='__main__':print(check())
