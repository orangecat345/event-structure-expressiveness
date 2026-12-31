"""Search the unavoidable lines within a single triple of active representatives."""
from localgrid import *
def reqs(Q):
    lines=[]
    for i,j,k in AX:
        for a,b in product((1,)if Q[i]<4 else (0,1),(1,)if Q[j]<4 else (0,1)):
            line=sum(1<<n for n,v in enumerate(CUBE) if v[i]==a and v[j]==b)
            lines.append((line,k,(a,b)))
    return lines
def allsets(T,Q):
    F,O=efficient(T,Q)
    req=reqs(Q)
    # work only with unions of required lines
    U={0}
    for l,k,p in req:
        U.update([m|l for m in U])
    return req,[m for m in U if m and safe(T,Q,F,m)]
def coverfee(T,Q,reward=None,detail=False):
    req,valid=allsets(T,Q)
    weights=defaultdict(list)
    for m in valid:
        v=0;pri=[]
        for j,(l,k,p) in enumerate(req):
            if m&l==l:v|=1<<j;pri.append((k,p))
        if not v:continue
        fee=1 if reward is None else reward(Q,m,pri)
        for i in sub(v,len(req)):weights[i].append((v,fee,m))
    @lru_cache(None)
    def search(r):
        if r==0:return 0,()
        i=(r&-r).bit_length()-1
        return min((c+v,M+(m,))for a,c,m in weights[i] for v,M in (search(r&~a),))
    val,chosen=search((1<<len(req))-1)
    return (val,chosen) if detail else val
def unit_cost(t,reward=None):
    T=tuple(axes(*t))
    total=0;hist=Counter()
    for Q in product((0,1,2,3,4,6,8,9),repeat=3):
        v=coverfee(T,Q,reward)
        n=1<<sum(j in (4,6)for j in Q)
        total+=v*n
        hist[v]+=n
    return total,hist
NORMAL=((7,7,7,7),)*3
if __name__=='__main__':
    for t in (SAMPLE,NORMAL):
        print(t,unit_cost(t))
