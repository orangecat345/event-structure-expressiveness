"""All necessary constraints from the two linked forks of each of three axes."""
from profiles import *
import json

def candidates():
    # Fill one XY square at the first position of Z. a,b concern XZ,
    # c,d concern YZ. S at every vertex is a joint star of at most 3 codes.
    nb=defaultdict(list)
    for x,y,z in sorted(SIG):nb[y,z].append(x)
    rows=defaultdict(list)
    for a,c in nb:
        for b,d in nb:
            if not ((b,c) in nb and (a,d) in nb):continue
            for p,q,r,s in product(nb[a,c],nb[a,d],nb[b,c],nb[b,d]):
                if (canlink(a,p,trans(c),q,trans(d)) and canlink(b,r,trans(c),s,trans(d))
                    and canlink(c,trans(p),trans(a),trans(r),trans(b))
                    and canlink(d,trans(q),trans(a),trans(s),trans(b))):
                    rows[p,q,r,s].append((a,b,c,d))
    return rows
def prism(rows):
    for xy,vs in rows.items():
        p,q,r,s=xy
        for a,b,c,d in vs:
            for e,f,g,h in vs:
                if (canlink(p,a,c,e,g) and canlink(q,a,d,e,h)
                    and canlink(r,b,c,f,g) and canlink(s,b,d,f,h)):
                    yield (xy,(a,e,b,f),(c,g,d,h))

@lru_cache(None)
def cost(p):
    f,v=score(p);g,w=score(transpose(p))
    demand(f==g,'transpose')
    return f,sum(v)+sum(w),v,w
def bivariate(p,q):
    return sum((46-i)*j+(46-j)*i for i,j in zip(p,q))
def charge(xy,xz,yz):
    a,ax,ai,aj=cost(xy)
    b,bx,bi,bk=cost(xz)
    c,cx,cj,ck=cost(yz)
    # Sum over all six orderings.
    return (180*(a+b+c)+bivariate(ai,bi)+bivariate(aj,cj)+bivariate(bk,ck),a+b+c,ax+bx+cx)
def solve(verbose=False):
    rows=candidates()
    if verbose: print('rows',len(rows),sum(len(v)for v in rows.values()),max(map(len,rows.values())),sum(len(v)**2 for v in rows.values()),flush=True)
    tab=Counter();ex={};count=0
    for t in prism(rows):
        count+=1
        val=charge(*t)
        tab[val]+=1
        ex.setdefault(val,t)
    if verbose:
        print('count, costs',count,len(tab))
        for v in sorted(tab)[:12]: print(v,tab[v],ex[v])
    return dict(count=count,distinct=len(tab),minimum=min(tab),examples=ex[min(tab)],quantity=tab[min(tab)])
if __name__=='__main__':print(solve(True))
