"""Split a cube of three genuine fork pairs by their linked directions."""
from collections import Counter
from itertools import combinations,product
from functools import lru_cache

# A non-dual axis sticks to one endpoint. 0 means the low branch,
# 1 the high branch. One terminal at each, two extra low predecessors,
# and one dual. Each role (target set, number of private input anchors).
roles=[((0,),1),((1,),1),((0,),2),((0,),2),((0,1),2)]
def toint(b):return sum(x<<(2-j)for j,x in enumerate(b))
def subpoints(m):
    return [i for i in range(8) if m>>i&1]
def permask(m,shift):
    return sum(1<<(v^shift)for v in subpoints(m))
def edges(m):
    return sum((x^y).bit_count()==1 for x,y in combinations(subpoints(m),2))
@lru_cache(None)
def fee(mask):
    # Count the mandatory planes containing a forbidden central corner,
    # plus one plane union if there remain any free planes, minus the base.
    extra=0
    for block in product(roles,repeat=3):
        centered=[p for p in product(*(x[0]for x in block)) if mask>>toint(p)&1]
        hit=0;loose=False
        for i,(choices,anchors) in enumerate(block):
            touched=len({p[i]for p in centered}) if anchors==2 else 0
            hit+=touched
            loose |= (touched<anchors)
        extra+=hit+int(loose)-1
    return extra
def profile_cost(M):
    fees=[fee(sum(1<<s for x in range(8) for s in M[x] if x^s==r)) for r in range(8)]
    return sum(fees)
def bits(m):
    return sum(1<<x for x in m)
if __name__=='__main__':
    for j in range(1,9):
        ll=sorted((fee(v),v)for v in range(256) if v.bit_count()==j)
        print(j,'minimum/maximum',ll[0][0],ll[-1][0], 'best', [subpoints(m) for f,m in ll if f==ll[0][0]][:5])
    print('independent choices')
    for j in range(1,5):
        print(j,sorted((sum(fee(1<<i)for i in m),m)for m in combinations(range(8),j)if not edges(bits(m)))[:4])
