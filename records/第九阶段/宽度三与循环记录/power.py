"""Lower bound by charging liftable plane unions at private positions."""
from linecost import *
from orbits import catalogue,HERE
from functools import lru_cache
def mincount(T,Q,F,rows):
    # Code price for covering a list of required subsets
    if any(not safe(T,Q,F,w)for w in rows):return 1000
    @lru_cache(None)
    def ok(u):return safe(T,Q,F,u)
    @lru_cache(None)
    def walk(rows):
        if not rows:return 0
        j=rows[0]
        state={j}
        for m in rows[1:]:
            state.update([m|u for u in state if ok(m|u)])
        return 1+min(walk(tuple(v for v in rows if v&u!=v))for u in state)
    return walk(rows)
def maximum(r):
    t=set(r)
    return tuple(sorted([v for v in t if not any(w!=v and v&w==v for w in t)],key=lambda x:(-x.bit_count(),x)))
def probes_private(U,Q,active):
    # For every pair fill at every private anchor of the remaining role.
    t=[m for m,_,_ in reqs(Q)]
    for n,(_,_,z) in enumerate(AX):
        if active>>n&1:
            for u in ((1,)if Q[z]<4 else (0,1)):
                t.extend(lift(m,z,u)for m in U[n])
    return maximum(t)
def horizon(T,Q):
    F,O=efficient(T,Q)
    costs=[1000]*8;forbid=set()
    cache={}
    for U in product(*O):
        for a in range(8):
            req=probes_private(U,Q,a)
            if req not in cache:cache[req]=mincount(T,Q,F,req)
            costs[a]=min(costs[a],cache[req])
    demand(costs[0] and max(costs)<1000,'bad costs',Q,costs)
    return costs
def indices(Q):return tuple(d*100+10*Q[i]+Q[j]for d,(i,j,k)in enumerate(AX))
def allprices(t):
    T=tuple(axes(*t))
    costs={}
    for q in product((0,1,2,3,4,6,8,9),repeat=3):
        v=horizon(T,q)
        for Q in product(*[(i,i+1)if i in (4,6)else(i,)for i in q]):costs[Q]=v
    return costs
