"""Unlabelled binary subspaces from column multiplicities and basis exchanges.
This generator and the labelled RREF orbit enumeration in exact.spaces
have different search spaces. Both are available for cross-checking.
"""
from exact import *
from itertools import combinations_with_replacement
from math import factorial
@lru_cache(None)
def vectors(rows):
    a=[0]
    for u in rows:a.extend([x^u for x in a])
    return tuple(sorted(a))
def kernel(n,rows):
    return [x for x in range(1<<n)if not any((x&u).bit_count()%2 for u in rows)]
def standard(n,r,cols):
    need(len(cols)==n)
    rows=()
    for i in range(min(r,n-r)):
        rows=reduce(rows,sum((1<<j)for j,c in enumerate(cols)if c>>i&1))
    if 2*r>n:
        raw=kernel(n,rows);rows=()
        for m in raw:rows=reduce(rows,m)
    need(len(rows)==r)
    return rows
def neighbours(m,k):
    # The current ordered basis consists of e_i. Replace it by another
    # ordered basis of columns, one pivot exchange (or swap) at a time.
    for i in range(k-1):
        a=1<<i;b=2*a
        yield tuple(sorted((x^(a|b) if bool(x&a)!=bool(x&b)else x)for x in m))
    for c in set(m):
        if c.bit_count()<2:continue
        for i in selected(c):
            a=1<<i
            yield tuple(sorted(x^(c^a)if x&a else x for x in m))
def ordered(m,k):
    def ok(t):
        h=()
        for x in t:h=reduce(h,x)
        return len(h)==k
    return factorial(k)*sum(ok(t)for t in combinations(sorted(set(m)-{0}),k))
def labelled(n,m):
    f=factorial(n)
    for v in Counter(m).values():f//=factorial(v)
    return f
def allmult(n,k):
    e=[1<<i for i in range(k)]
    unseen={tuple(sorted(e+list(t)))for t in combinations_with_replacement(range(1<<k),n-k)}
    for m in sorted(unseen):
        if m not in unseen:continue
        queue=[m];unseen.remove(m);orbit={m}
        while queue:
            z=queue.pop()
            for x in neighbours(z,k):
                if x not in orbit:
                    unseen.remove(x)
                    orbit.add(x);queue.append(x)
        # For a fixed labelled subspace each choice of ordered basis
        # of distinct column values gives one normalized generator matrix.
        count=sum(labelled(n,x)for x in orbit)
        size,rem=divmod(count,ordered(m,k));need(not rem)
        yield m,size,len(orbit)
def gaussian(n,r):
    if not r:return 1
    return math.prod(2**n-2**i for i in range(r))//math.prod(2**r-2**i for i in range(r))
@lru_cache(None)
def catalogue(n):
    out=[]
    for k in range(n//2+1):
        first=len(out)
        for m,size,num in allmult(n,k):
            for r in sorted({k,n-k}):
                rows=standard(n,r,m)
                vs=sorted(vectors(rows)[1:],key=lambda w:(w.bit_count(),w))
                h=();basis=[]
                for v in vs:
                    a=reduce(h,v)
                    if h!=a:
                        h=a;basis.append(v)
                        if len(basis)==r:break
                need(rows==h)
                out.append((rows,tuple(basis),size,num,m))
        for r in {k,n-k}:
            need(sum(cnt for rows,_,cnt,_,_ in out[first:]if len(rows)==r)==gaussian(n,r))
    return sorted(out,key=lambda e:(len(e[0]),e[0]))
def clean(n,w):
    return [(r,b,o)for r,b,o,_,_ in catalogue(n)if all(v.bit_count()<=w for v in b)]
def match(n,w,full=False):
    group=clean(n,w)
    if full:
        raw,num=spaces(n,w)
        # Each labelled space in the RREF walk has an orbit under adjacent
        # coordinate swaps. Map all our generators to that same orbit.
        q={r:cnt for r,_,cnt in raw}
        for r,b,o in group:
            seen={r};stack=[r]
            while stack:
                row=stack.pop()
                for i in range(n-1):
                    v=swap(row,i)
                    if v not in seen:
                        seen.add(v);stack.append(v)
            need(len(seen)==o)
            need(q.pop(min(seen))==o)
        need(not q and num==sum(o for _,_,o in group))
    else:
        z=sub_n(n,w)
        need(sum(o for _,_,o in group)==len(z))
        for r,b,o in group:
            x=sum(1<<k for k in kernel(n,r))
            need(x in z and len(z[x])==len(b))
    return len(group),sum(o for _,_,o in group)
def sub_n(n,w):
    from brute import subspaces
    return subspaces(n,w)
def demo(n):
    import time
    t=time.monotonic()
    c=catalogue(n)
    print(n,len(c),sum(o for _,_,o,_,_ in c),round(time.monotonic()-t,2))
    print([(w,len(clean(n,w)),sum(o for _,_,o in clean(n,w))) for w in range(1,n+1)])
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):demo(n)
