"""Exact integer checks for lower bounds with 4,5,6,7 slots."""
import json
from itertools import product
from collections import Counter
from cube import fee,edges,subpoints,permask,bits,profile_cost
from reference import demand
# (denominator, four weights by Hamming weight, F-price floor, desired bound)
PRICE={1:(1,(12,12,12,12),12,96),
       2:(5,(225,225,128,31),256,417),
       3:(6,(206,231,160,18),480,640),
       4:(6,(486,293,137,18),897,1196)}
def residual(r,limit=None,rate=26,collect=None):
    d,p,z,t=PRICE[r]
    bound=t if limit is None else limit
    gap=d*bound-8*z
    def mass(m):return sum(p[u.bit_count()]for u in subpoints(m))
    row=[(mass(m)+d*rate*edges(m)-z,m)for m in range(256) if m.bit_count()==r]
    col=[(fee(m)*d-mass(m),m)for m in range(256)]
    demand(min(row)[0]>=0 and min(col)[0]>=0,'invalid prices',r)
    result=dict(r=r,checked_rows=len(row),checked_columns=len(col),z=z,d=d,gap=gap)
    if gap<=0:
        demand(8*z>=d*bound,'weak dual')
        return {**result,'lower':bound}
    # At depth k the first k endpoint masks have been fixed. In column s
    # these are precisely the entries u with s xor u < k. Complete each
    # column independently to bound any descendant from below.
    rows=sorted((v,subpoints(m))for v,m in row if v<gap)
    cols=[(v,m) for v,m in col if v<gap]
    best=[[[gap]*256 for _ in range(8)] for _ in range(9)]
    for k,s in product(range(9),range(8)):
        assigned=permask((1<<k)-1,s)
        for v,m in cols:
            w=m&assigned
            best[k][s][w]=min(v,best[k][s][w])
    nodes=[0]*9;pruned=[0]*9
    def visit(chosen,spent,C):
        k=len(chosen)
        nodes[k]+=1
        if spent+sum(b[a]for b,a in zip(best[k],C))>=gap:
            pruned[k]+=1
            return
        if k==8:
            cost=profile_cost(chosen)+rate*sum(edges(bits(x))for x in chosen)
            if collect is None:raise ValueError(('counterexample',cost,chosen))
            collect.append((cost,chosen))
            return
        for q,u in rows:
            if spent+q>=gap: break
            D=C.copy()
            for i in u:D[k^i]|=1<<i
            visit(chosen+[u],spent+q,D)
    visit([],0,[0]*8)
    return {**result,'rows':len(rows),'cols':len(cols),'visited':nodes,'pruned':pruned,'lower':bound if collect is None else None}

def audit():return [residual(r)for r in (1,2,3,4)]
if __name__=='__main__':print(json.dumps(audit(),indent=2))
