"""Exchange ordered blocks and also flip each block independently.
Only integer and rational operations are used, including the entropy check.
"""
from swaps import *
from fractions import Fraction as Q
from functools import lru_cache
ROWS=tuple(combinations_with_replacement(pairs,2))
COLS=tuple(combinations_with_replacement(letters,2))
CAT=tuple(0 if p==q else 1 if set(p)&set(q) else 2 for p,q in ROWS)
HIT=tuple(sum(1<<j for j,(p,q) in enumerate(ROWS)
        if (x in p and y in q) or (x in q and y in p))for x,y in COLS)
SIZE=[len(ROWS),len(COLS)]
FULL=(1<<len(ROWS))-1
WIN=((0,1,0,1),(0,1,1,2),(1,6,2,2),(2,2,0,1),(3,2,0,1))
def group(used,i):
    a=[CAT[j]for j in select(used)]
    return tuple(a.count(j)for j in range(3))+(multiplicity(COLS[i]),)
def signatures():
    @lru_cache(None)
    def walk(z):
        if not z:return {():()}
        opts={}
        for i,m in enumerate(HIT):
            if not m&z:continue
            v=group(m&z,i)
            for sig,seq in walk(z&~m).items():
                opts.setdefault(tuple(sorted((v,)+sig)),(''.join(COLS[i]),)+seq)
        return opts
    a=walk(FULL)
    # Reverse the direction. Enumerate subsets of columns by a last item,
    # allowing zero gains as well. Compute hits independently.
    hit=[{j for j,w in enumerate(ROWS)if any(all(x in p for x,p in zip(u,w))
                  for u in permutations(v))}for v in COLS]
    covered=[set()];high=[{()}]
    for s in range(1,1<<len(COLS)):
        seen=set()
        for i in select(s):
            u=s^(1<<i)
            new=hit[i]-covered[u]
            left=covered[u]|hit[i]
            counts=Counter(CAT[j]for j in new)
            v=(counts[0],counts[1],counts[2],1+int(COLS[i][0]!=COLS[i][1]))
            if new:seen.update(tuple(sorted(t+(v,)))for t in high[u])
            else:seen.update(high[u])
        covered.append(left);high.append(seen)
    need(len(a)==255 and set(a)==high[-1] and covered[-1]==set(range(len(ROWS))))
    return a,walk.cache_info().misses

def poly(t):return 6*t**7+12*t**5+t**2-6
def interval():
    t=Q(8045025229058813,10**16);u=t+Q(1,10**16)
    need(0<t<u<1 and poly(t)<0<poly(u))
    def raw(z):return (1/(2*z**5)-1,Q(1),2/z**2-1)
    def norm(v):return 6*v[0]+12*v[1]+3*v[2]
    top=raw(t);bot=raw(u)
    need(all(0<v<=w for v,w in zip(bot,top)))
    return (t,u),tuple(v/norm(top)for v in bot),tuple(v/norm(bot)for v in top)
def mass(v,h):return sum(a*b for a,b in zip(v[:3],h))
def prob(v,h):return mass(v,h)/v[-1]
@lru_cache(None)
def logbound(y):
    # 1 <= y <= 2. Bound ln y with the first 16 odd powers.
    need(1<=y<=2)
    z=(y-1)/(y+1)
    a=2*sum(z**i/i for i in range(1,33,2))
    return a,a+2*z**33/(33*(1-z*z))
def inverse(x):
    need(0<x<1)
    k=0
    while x<Q(1,2):k+=1;x*=2
    return tuple(a+k*b for a,b in zip(logbound(1/x),logbound(Q(2))))
SCALE=10**12
def floor(y):return y.numerator//y.denominator
def bounds(v,l,u):
    a=mass(v,l);b=mass(v,u)
    need(0<a<=b<1)
    return (floor(SCALE*a*inverse(b/v[-1])[0]),-floor(-SCALE*b*inverse(a/v[-1])[1]))
def verify():
    sig,n=signatures()
    (t,u),low,high=interval()
    need(n==250)
    table={v:bounds(v,low,high)for s in sig for v in s}
    ent={s:tuple(sum(table[v][i]for v in s)for i in range(2))for s in sig}
    gap=min(e[0]for s,e in ent.items()if s!=WIN)-ent[WIN][1]
    need(gap>9*SCALE//1000)
    # R per road: R^6 x_B x_C^2 = 1
    def price(h):return prob(WIN[1],h)*prob(WIN[2],h)**2
    z=Q(2449614622407,10**12);w=z+Q(1,10**12)
    need(z**6*price(high)<1<w**6*price(low) and 6**3<z**6 and w**6<432)
    return dict(types=SIZE,states=n,signatures=len(sig),root=list(map(str,(t,u))),
                per_road=list(map(str,(z,w))),weights=WIN,sequence=sig[WIN],
                log_scale=SCALE,gap=gap,extrema=ent[WIN],groups=len(table))
if __name__=='__main__':print(verify())
