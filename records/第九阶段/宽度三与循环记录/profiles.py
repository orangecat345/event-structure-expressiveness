"""Finite profiles for three coupled copies. Symbols are strong, same-context partners."""
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from reference import demand

BITS=range(2)
CORNERS=tuple(product(BITS,repeat=2))
# An unoriented symbol (-1) names a code with no same-context partner.
TRIPLES=tuple(t for t in product((-1,0,1), repeat=3) if {0,1}<=set(t))
def mat(x,y):
    return sum({1<<(2*a+b) for a,b in zip(x,y) if min(a,b)>=0})
def trans(m):
    return (m&9)|((m&2)<<1)|((m&4)>>1)
def allsig():
    d=defaultdict(set)
    for x,y,z in product(TRIPLES,repeat=3):
        sx,sy,sz=mat(x,y),mat(x,z),mat(y,z)
        demand(0<min(sx,sy,sz) and max(sx,sy,sz)<15,'logic')
        d[sx,sy,sz].add(tuple(sorted(zip(x,y,z))))
    return d
SIG=allsig()
SATS={i for i in range(1,15) if i.bit_count()==3}
@lru_cache(None)
def canlink(xy,xza,yza,xzb,yzb):
    la=SIG.get((xy,xza,yza),())
    lb=SIG.get((xy,xzb,yzb),())
    if not la or not lb:return False
    if xy not in SATS:return True
    # When the XY relation uses three cells, its labelling is unique.
    # X,Y order fixed by the common first two fields. Linked positions
    # of the Z fork have opposite raw sides but identical orientations.
    for a in la:
        for b in lb:
            if all(any(v==w==r for (_,_,v),(_,_,w) in zip(a,b)) for r in BITS):
                return True
    return False

# A row: list of possible routes. A route gives A/B, direction in
# common coordinates (raw side XOR A/B), and index of the centre source.
B=[]
for a in BITS:
    for s in BITS:B.append(((a,s,0),))
for a in BITS:
    for _ in BITS:B.append(((a,a,0),))
for s in BITS:B.append(((0,s,0),(1,s,1)))
# The last two double routes go to different central corners from different sources.
def rowtype(i):
    return 'TPD'[(i>=4)+(i>=8)]
def bit(s,t):
    return 1<<(2*s+t)
def conflict(profile,h,k):
    # At a missing strong pair a witness cannot cover 00,01,10.
    # If three strong pairs occur, the remaining pair cannot be seen
    # even via the projections of the same code (00 and 11).
    weak=strong=0
    for x,s,i in B[h]:
        for y,t,j in B[k]:
            mask=profile[x*2+y]
            if not mask&bit(s,t):
                if mask in SATS: weak|=bit(i,j)
                else:strong|=bit(i,j)
    return strong,weak
@lru_cache(None)
def cell(hp,kp,strong,weak):
    if strong==weak==0:return 0
    required=[10,12]+[3]*hp+[5]*kp
    allowed=[]
    for block in range(1,16):
        ok=True
        for x,y in CORNERS:
            start=bit(x,y)
            if not start&block:continue
            if weak&start and block&(3<<(2*(1-x))) and block&(5<<(1-y)):ok=False
            if strong&start and block&bit(x,1-y) and block&bit(1-x,y):ok=False
        if ok:allowed.append(block)
    for n in range(1,len(required)+1):
        if any(all(any(b&u==u for b in pack) for u in required) for pack in combinations(allowed,n)):
            return n-1
    raise AssertionError('no line')
def score(p):
    F=0;d=[0]*10
    for h,k in product(range(10),repeat=2):
        a,b=conflict(p,h,k)
        if not a|b: continue
        F+=cell(h>=4,k>=4,a,b)
        d[h]+=(k>=4)
    return F,tuple(d)
@lru_cache(None)
def transpose(p):return tuple(trans(p[2*y+x]) for x,y in CORNERS)
if __name__=='__main__':
    print(len(SIG), Counter(sum(a in SATS for a in s) for s in SIG))
    print('masks',Counter(len(x) for x in SIG.values()),len(TRIPLES))
    for p in [(7,7,7,7),(7,11,13,14),(6,6,6,6),(9,9,9,9)]:
        print(p,score(p))
    print('raw link', sum(canlink(*s)for s in product(range(1,15),repeat=5) if s[:3] in SIG))
