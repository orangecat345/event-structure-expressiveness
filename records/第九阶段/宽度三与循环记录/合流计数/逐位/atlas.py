"""Generate feasible binary-cell frontiers. Every finite lower-bound claim
is listed separately as a search query or follows from the n-bit theorem.
"""
from profiles import *
from census import test,compile_cut
from two import build,sizes
from fan import grade
from tempfile import TemporaryDirectory
def proposals(n,w,lamp):
    yield network(n,w,lamp)
    if lamp or w==1:return
    yield network(n,w,True)
    if w<3:return
    if n in (4,5,7):
        rows=build(sizes(n,3))
        if max(m.bit_count()for _,m in rows)<=w:
            yield rows
            if n==7:yield build(sizes(n,3),[0])
@lru_cache(None)
def frontier(n,w,lamp):
    rows=[]
    for r in proposals(n,w,lamp):
        key=grade(n,w,lamp,r)
        rows.append(dict(L=len(r),K=key[0],W=key[1],D=key[2],rows=r))
    z=[]
    for e in sorted(rows,key=lambda t:(t['L'],t['K'])):
        if not z or e['K']<z[-1]['K']:z.append(e)
    need((z[0]['L'],z[0]['K'])==budget(n,w,lamp))
    return z
def pairs(n,w,lamp):
    return [(e['L'],e['K'])for e in frontier(n,w,lamp)]
def catalogue_rows(top):
    return [dict(n=n,w=w,lamp=b,frontier=frontier(n,w,b))
              for n in range(1,top+1)for w in range(1,n+1)for b in (False,True)]
def queries(top):
    # Width 1 or 2: closed forms from the independent all-n proofs.
    # A minimum-bit point is covered by the all-n structural theorem.
    # Otherwise check at each step just before a change, and at infinity.
    req={}
    for n in range(3,top+1):
        for w in range(3,n+1):
            for mode in (False,True):
                costs=pairs(n,w,mode)
                for i,(fee,k)in enumerate(costs):
                    cap=costs[i+1][0]-1 if i+1<len(costs)else 0
                    if cap==costs[0][0]:continue
                    key=(n,mode,k,cap)
                    req[key]=max(req.get(key,0),w)
    return sorted((n,w,b,k,lim)for (n,b,k,lim),w in req.items())
def check_covered(top):
    q=queries(top)
    count=0
    for n in range(3,top+1):
        for w in range(3,n+1):
            for lamp in (False,True):
                v=frontier(n,w,lamp)
                for fee in range(v[0]['L']+1,v[-1]['L']+2):
                    target=min(z['K']for z in v if z['L']<=fee)
                    need(any(nn==n and b==lamp and width>=w and
                           (cap==0 or fee<v[-1]['L']and cap>=fee) and k>=target
                             for nn,width,b,k,cap in q),n,w,lamp,fee)
                    count+=1
    return [count,q]
def record(r):
    return [(e['L'],e['K'])for e in r['pareto']]
def python_checks(large=False):
    items=[]
    for n,w in ([(n,w)for n in range(1,7)for w in range(1,n+1)]if not large else
                    [(7,3),(7,5),(7,7),(8,3),(8,8),(9,9)]):
        for lamp in (True,False):
            q=visits(n,w,lamp,clean(n,w),force=False)
            need(record(q)==pairs(n,w,lamp))
            items.append([n,w,lamp,q['orbits'],q['spaces'],q['nodes'],record(q)])
    return items
def census(top,trace=False):
    import time
    start=time.monotonic()
    items=[]
    with TemporaryDirectory()as path:
        exe=compile_cut(path)
        for t in queries(top):
            a=test(exe,*t)
            if trace:print(t,a['total'],round(time.monotonic()-start,2),flush=True)
            items.append(a)
        # A one-code-better target is no longer impossible. Verify returned
        # witnesses by reconstructing deterministic transitions on all cuts.
        pos=[]
        for a in [(4,3,False,8,4),(5,4,False,14,7),(6,3,True,26,6),
                  (7,6,False,45,10),(7,6,False,44,12)]:
            pos.append([a,test(exe,*a,witness=True)])
    return dict(proofs=items,controls=pos)
if __name__=='__main__':
    n=int(sys.argv[1])
    print(check_covered(n))
    for i in range(1,n+1):
        print(i,' '.join(f'{w}='+str(pairs(i,w,False))for w in range(2,i+1)))
    if '--run'in sys.argv:print(census(n,True)['controls'])
