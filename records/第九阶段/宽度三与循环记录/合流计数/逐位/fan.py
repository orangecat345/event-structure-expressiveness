"""Match minimum-bit binary architectures with explicit write-incidence
and peak fan-out caps. Nondominated means componentwise (K,W,D).
"""
from binary import *
from collections import Counter
from itertools import combinations_with_replacement
from join import simulate
from exact import as_cells
def grade(n,w,lamp,rows):
    used=[sum((x>>i)&1 for op,x in rows)for i in range(n)]
    v=simulate(n,list(as_cells(rows)),lamp)
    need(v['max_writers']<=w)
    return v['states'],sum(used),max(used)
def split(m,total,cap):
    need(m<=total<=m*cap or m==total==0)
    if not m:return []
    q,r=divmod(total,m)
    return [q+1]*r+[q]*(m-r)
def tree(nodes,t,d,limited):
    # nodes[:t] are pairs. When limited=True, no two of those
    # vertices may be adjacent. The input degrees are consumed.
    live=set(range(len(nodes)))
    out=[]
    while len(live)>=2:
        if len(live)==2:
            a,b=sorted(live);need(d[a]==d[b]==1)
        else:
            leaves=[i for i in sorted(live)if d[i]==1]
            a=leaves[0]
            # First remove a pair leaf on a singleton. If none exists
            # then remove a singleton leaf on a pair when possible.
            uses=[i for i in sorted(live)if d[i]>=2 and (not limited or max(i,a)>=t)]
            need(uses,d,t,live);b=uses[0]
        need(not limited or max(a,b)>=t)
        out.append(('x',nodes[a]|nodes[b]))
        d[a]-=1;d[b]-=1;live.remove(a)
    need(not any(d))
    return out
def candidate(n,w,t,cap):
    # Return a minimum-write tree for a fixed pairing count and peak cap.
    need(n>=1 and w>=2 and 0<=2*t<=n)
    u=n-2*t;g=u+t
    groups=[3<<(2*i) for i in range(t)]+[1<<i for i in range(2*t,n)]
    rows=[('o',m)for m in groups[:t]]
    if g==1:return rows if cap>=t else None
    if w==2 and t:return None
    mass=2*g-2
    h=max(t,mass-u*cap)
    if h>min((cap-1)*t,mass-u) or (w==3 and h>g-1):return None
    if not (u<=mass-h<=u*cap):return None
    d=split(t,h,cap-1)+split(u,mass-h,cap)
    return rows+tree(groups,t,d,w==3)
def families(n):
    # A size >=4 is dominated by splitting into a pair and the rest
    # at no larger state cost and strictly fewer wires.
    for t in range(n//3+1):
        for s in range((n-3*t)//2+1):
            yield [3]*t+[2]*s+[1]*(n-3*t-2*s)
def together(groups):
    rows=[];i=0
    for b in groups:
        z=[1<<j for j in range(i,i+b)]
        rows+=chain(z)+[('x'if b==1 else'o',sum(z))]
        i+=b
    return rows
def alternatives(n,w,lamp):
    if n==1 or w==1:
        yield network(n,w,lamp)
        return
    if lamp:
        for p in families(n):
            if max(p)<=w:yield together(p)
    else:
        if n==3 and w>=3:yield network(3,w,False)
        for t in range(1+n//2):
            for d in range(1,n+1):
                a=candidate(n,w,t,d)
                if a is not None:yield a
def insert(front,key,row):
    def le(x,y):return all(i<=j for i,j in zip(x,y,strict=True))
    if any(le(x,key)for x in front):return
    for x in list(front):
        if le(key,x):del front[x]
    front[key]=row
def frontier(n,w,lamp):
    need(1<=n<=14 and w>=1)
    m={}
    seen=set()
    for rows in alternatives(n,w,lamp):
        if tuple(rows) in seen:continue
        seen.add(tuple(rows))
        p=grade(n,w,lamp,rows)
        insert(m,p,rows)
        need(len(rows)==budget(n,w,lamp)[0])
    need(min(k for k,_,_ in m)==budget(n,w,lamp)[1])
    return [dict(K=k,W=h,D=d,cells=m[k,h,d])for k,h,d in sorted(m)]
def peak2(n,w,lamp=False):
    if n==1:return 2 if lamp else 1
    if w==1:return 1<<n
    h=pair_cost(n)
    if lamp:return h
    a=2**(n-1)
    if w>=3 and n==3:return 3
    if n>=5 and w>=3 or n==4 and w>=4:a=fresh_class(n,2)
    return min(a,h)
def check_peak(limit):
    for n in range(2,limit+1):
        for w in (2,3,4):
            for lamp in (True,False):
                target=peak2(n,w,lamp)
                sub=peak2(n-1,w,True)+peak2(n-1,w,lamp)
                need(sub>=target)
                tlist=[t for t in range(1+min(2,n//2)) if not(t and w==2 and n>2)
                       and not(w==3 and t==2 and n==4)]
                upper=pair_cost(n)
                if not lamp:
                    if w>=3 and n==3:upper=3
                    else:upper=min([upper]+[fresh_class(n,t)for t in tlist])
                need(upper==target)
                if n>=6:need(target==pair_cost(n))
    return limit
def display(n,w,lamp):
    for x in frontier(n,w,lamp):
        print(x['K'],x['W'],x['D'],' '.join(op+'('+','.join(str(i+1)for i in selected(m))+')'for op,m in x['cells']))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('w',type=int)
    p.add_argument('--lamp',action='store_true')
    a=p.parse_args();display(a.n,a.w,a.lamp)
