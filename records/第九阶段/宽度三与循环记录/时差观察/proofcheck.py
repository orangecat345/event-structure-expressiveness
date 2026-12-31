"""Check complete upper and lower certificates on all admissible measurement
errors without invoking the optimizer. Context is (corner,sign,x,y).
"""
from itertools import product,combinations
from fractions import Fraction as F
from functools import lru_cache
from bisect import bisect_left,bisect_right
from collections import defaultdict
import json,lzma
from transfer import load,REF,fifo
from meter import need
AXES=('gap','pulse','late')
def decode(proof):
    # At a reading strictly inside (x-h,x+h), the possible sorted ranks
    # form a closed integer range. No interval arithmetic rounding is used.
    limit=F(proof['stop'])
    banks=proof['bank']
    @lru_cache(None)
    def ranges(corner,k,x):
        t=banks[k]
        unit=REF[corner]if t['scaled']else 1
        cuts=[F(v)*unit for v in t['tests']]
        need(cuts==sorted(set(cuts)))
        return range(bisect_right(cuts,x-limit),bisect_left(cuts,x+limit)+1)
    return ranges
def can_read(row,budget):
    @lru_cache(None)
    def test(part,d):
        if len({y for x,y in part})==1:return True
        if d==0 or len({y for x,y in part})>1<<d:return False
        # An index j on the sorted rank is the answer to the jth original query.
        for k in range(3):
            values=sorted({x[k]for x,y in part})
            for t in values[1:]:
                if test(tuple(v for v in part if v[0][k]<t),d-1)and test(tuple(v for v in part if v[0][k]>=t),d-1):return True
        return False
    res=test(tuple(row.items()),budget)
    test.cache_clear()
    return res
def upper(proof,contexts,binary):
    data=defaultdict(dict);bounds=decode(proof)
    for ctx,p,q,r,y in contexts:
        for code in product(*(bounds(ctx[0],k,v)for k,v in zip(AXES,[p,q,r]))):
            prev=data[ctx].setdefault(code,y)
            need(prev==y,'ambiguous rank',ctx,code,prev,y)
    need(all(can_read(row,2 if binary else 3)for row in data.values()),'query tree too deep')
    return sum(map(len,data.values()))
def target(p,binary):
    return p.answer if not binary or p.answer=='1'else '!'
def lower(proof,kind,index,binary):
    # On a pair the threshold must split the CLOSED error boxes strictly on the left.
    allowed={'absolute':[False],'scaled':[True],'mixed':[False,True]}[kind]
    eps=F(proof['start'])
    cells=[]
    for u,v in proof['dual']:
        x=index[tuple(u)];y=index[tuple(v)]
        need(x.context==y.context and target(x,binary)!=target(y,binary))
        choices={}
        for k in AXES:
            a,b=sorted((getattr(x,k),getattr(y,k)))
            for norm in allowed:
                unit=REF[x.corner]if norm else 1
                if a+eps<b-eps:choices[k,norm]=((a+eps)/unit,(b-eps)/unit)
        need(choices)
        cells.append(choices)
    for r,s in combinations(cells,2):
        for k in r.keys()&s.keys():
            u,v=r[k];a,b=s[k]
            need(v<=a or b<=u,'common separator',k)
    prices=[len(proof['bank'][k]['tests'])for k in AXES]
    need(all(proof['bank'][k]['scaled']in allowed for k in AXES))
    need(prices==proof['prices'] and sum(prices)==len(cells))
def check():
    proof=json.loads(lzma.decompress((fifo.EVIDENCE/'precision.json.xz').read_bytes()))
    need(set(proof)=={'fine','binary'})
    rows=load()
    index={(r.bench,r.corner,r.row):r for r in rows}
    need(len(rows)==len(index)==32296)
    stats={}
    for name,groups in proof.items():
        need(set(groups)=={'impossible','absolute','scaled','mixed'})
        binary=name=='binary'
        p,q=[index[tuple(k)]for k in groups['impossible']]
        need(p.context==q.context and target(p,binary)!=target(q,binary)and
             max(abs(getattr(p,k)-getattr(q,k))for k in AXES)<=5)
        contexts={(r.context,r.gap,r.pulse,r.late,target(r,binary))for r in rows}
        # Independent depth lower bound using only fixed-width samples.
        fixed=[r for r in rows if r.context==('ssg_v0p81_-40c',1,0,1) and r.pulse==292 and not r.late and r.gap>=80]
        seq=[target(r,binary)for r in sorted(fixed,key=lambda r:r.gap)]
        changes=sum(x!=y for x,y in zip(seq,seq[1:]))
        need(changes.bit_length()==(2 if binary else 3))
        for kind in ('absolute','scaled','mixed'):
            last=0;results=[]
            for row in groups[kind]:
                need(last==F(row['start'])<F(row['stop']))
                last=F(row['stop'])
                lower(row,kind,index,binary)
                count=upper(row,contexts,binary)
                results.append((row['start'],sum(row['prices']),count))
            need(last==F(5,2))
            stats[name+'_'+kind]=results
    return stats
if __name__=='__main__':
    s=check()
    print('precision certificates:',sum(map(len,s.values())))
    for k,v in s.items():print(k,v[0],v[-1])
