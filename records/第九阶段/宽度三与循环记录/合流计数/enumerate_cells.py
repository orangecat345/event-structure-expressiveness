"""Compare all pair-local state partitions, independently of the formulas.
A partition is the set of cut pairs which it identifies. Combining cells
intersects these sets. Future fresh arrivals check consistency per cell.
"""
from itertools import combinations
from collections import Counter
import time
from join import need,selected
def partitions(k,p=(0,)):
    if len(p)==k:yield p;return
    for i in range(max(p)+2):yield from partitions(k,p+(i,))
def valid(p):
    w=(len(p)-1).bit_length();succ={}
    for i,x in enumerate(p):
        for t in range(w):
            if i>>t&1:continue
            if succ.setdefault((x,t),p[i|(1<<t)])!=p[i|(1<<t)]:return False
    return True
def reps(pair):
    # Count the minimum sum of per-cell widths for each local relation.
    z={}
    for p in partitions(4 if pair else 2):
        if valid(p):z[p]=(len(set(p))-1).bit_length()
    return z
def universe(n):
    m=1<<n
    return tuple((i,j)for j in range(m)for i in range(j))
def eq(values,pairs):return sum(1<<k for k,(i,j)in enumerate(pairs)if values[i]==values[j])
def expand(n,pairs,word,ids):
    return eq(tuple(word[sum(((s>>i)&1)<<j for j,i in enumerate(ids))]for s in range(1<<n)),pairs)
def histogram(n,trace=False,cap=3_000_000):
    need(n>=1)
    pairs=universe(n)
    sets={}
    if n==1:cells=[(0,)]
    else:cells=list(combinations(range(n),2))
    allowed=reps(n!=1)
    # All cells with identical permitted writer set can first be combined
    # into a single reachable-state product. It has one of the same partitions.
    states={(1<<len(pairs))-1:0}
    for ids in cells:
        choices=[(expand(n,pairs,p,ids),c)for p,c in allowed.items()]
        old=states.copy()
        for a,c in old.items():
            for m,d in choices:
                new=a&m
                if states.get(new,999)>c+d:states[new]=c+d
        if trace:print(ids,len(states),flush=True)
        if len(states)>cap:raise ValueError('configured census cap',len(states))
    full=(1<<n)-1
    proper=sum(1<<k for k,(i,j)in enumerate(pairs)if j!=full and (i&j)==i)
    held=proper|sum(1<<k for k,(i,j)in enumerate(pairs)if j==full)
    same=Counter();persistent=Counter();total=Counter()
    # Each class contributes precisely its least-numbered member.
    masks=[((1<<j)-1)<<(j*(j-1)//2) for j in range(1,1<<n)]
    for s,v in states.items():
        total[v]+=1
        if s&proper:continue
        k=1+sum(not s&m for m in masks)
        same[k,v]+=1
        if not s&held:persistent[k,v]+=1
    def brief(r):
        return dict(census=sum(r.values()),min_states=min(k for k,c in r),min_bits=min(c for k,c in r),
            optimum=[[k,v,t]for (k,v),t in sorted(r.items())
                if k==min(j for j,c in r)or v==min(c for j,c in r)])
    return dict(n=n,all=len(states),fresh=brief(same),persistent=brief(persistent))
if __name__=='__main__':
    import sys
    print(reps(True))
    for n in range(1,1+int(sys.argv[1])):
        t=time.monotonic()
        print(histogram(n,True),round(time.monotonic()-t,3))
