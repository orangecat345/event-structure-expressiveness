"""Symmetries of linked endpoint tables. All representatives checked locally."""
from reference import HERE,demand
from itertools import permutations,product
from functools import lru_cache
from collections import Counter
from profiles import transpose,bit,BITS,CORNERS
from strength import axes
from improve import detailed
@lru_cache(None)
def flipmask(m,u,v):
    return sum(bit(i^u,j^v)for i,j in CORNERS if m&bit(i,j))
@lru_cache(None)
def flip(p,u,v):
    return tuple(flipmask(p[2*(x^u)+(y^v)],u,v)for x,y in CORNERS)
def image(t,p,r):
    a,b,c=t
    m=(((),a,b),(transpose(a),(),c),(transpose(b),transpose(c),()))
    return tuple(flip(m[p[i]][p[j]],r[i],r[j])for i,j in ((0,1),(0,2),(1,2)))
def orbit(t):
    return {image(t,p,r)for p in permutations(range(3))for r in product(BITS,repeat=3)}
def cheap(path=HERE/'scratch'/'all134.txt'):
    out={}
    with path.open() as f:
        for line in f:
            n,*a=map(int,line.split())
            T=tuple(tuple(a[i:i+4])for i in (0,4,8))
            demand(T not in out,'duplicate',T)
            out[T]=n
    return out
def catalogue(path=HERE/'scratch'/'all134.txt'):
    tab=cheap(path)
    seen=set()
    for t in sorted(tab,key=lambda x:(tab[x],x)):
        if t in seen:continue
        o=orbit(t)
        demand(all(tab[x]==tab[t]for x in o),'orbit mismatch',t)
        seen.update(o)
        d=detailed(tuple(axes(*t)))
        demand(d[0]==tab[t],'fee mismatch',t,d,tab[t])
        yield t,len(o),d
if __name__=='__main__':
    d=list(catalogue())
    print('raw',sum(x[1]for x in d),'orbits',len(d))
    print(Counter(x[2][0]//500 for x in d))
    for i in d[:8]:print(i)
