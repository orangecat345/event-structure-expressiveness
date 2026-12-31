"""Prefix observation, one message chosen from d, the receiver knows context.
Closed-form answer for nested visibility with non-returning labels.
The lower witnesses use only simultaneous R04 requests of width 2000 ps.
The upper bound is audited on all records by prefixcheck.py.
"""
from itertools import product,combinations
from collections import defaultdict
from functools import lru_cache
from bisect import bisect_right
import json,sys
import transfer as T
from meter import need
V=tuple(range(0,1201,5))
CORNERS=tuple(T.REF)
ALL=tuple(range(4))
COVER=[v for n in range(1,5)for v in combinations(ALL,n)]
FILE=T.fifo.EVIDENCE/'alphabet.json'
def compact(sub):return ''.join(map(str,sub))
def load():
    tab={}
    for x in T.pins.load():
        if x.skew or (x.width,x.width1)!=(2000,2000):continue
        if x.mode==1 and x.x==x.y:d=0
        elif x.mode==6 and x.offset>0:
            need(x.x!=x.y)
            d=x.offset
        else:continue
        # The stable input is observed as (y,y). A changing input starts
        # at (y,y) as well, and flips to (1-y,y) at d.
        key=(CORNERS.index(x.corner),x.y,d)
        need(key not in tab)
        tab[key]=x.lag,T.record(x).answer,x.row
    need(set(tab)==set(product(ALL,(0,1),V)))
    return tab
def char(a,binary):return '!'if binary and a!='1'else a
def profiles(tab,binary):
    out={}
    for c,y in product(ALL,range(2)):
        time={tab[c,y,d][0]for d in V}
        need(len(time)==1)
        steps=[]
        for d in V:
            raw=tab[c,y,d]
            v=char(raw[1],binary)
            if not steps or steps[-1][1]!=v:steps.append((d,v))
        need([v for t,v in steps]==(['1','!']if binary else ['1','?','D']))
        out[c,y]=(time.pop(),tuple(d for d,v in steps[1:]))
    return out
def price(profile,corners,h):
    first=[];extra=set()
    for c,y in product(corners,(0,1)):
        notify,changes=profile[c,y]
        deadline=notify-h
        if deadline>=V[-1]:continue
        # Zero denotes 'no edge'. Positive values <= deadline are visible.
        u=V[bisect_right(V,deadline)]
        first.append(max(u,changes[0]))
        extra.update(t for t in changes if t>u)
    if not first:return (),[0]
    cuts=tuple(sorted(extra|{min(first)}))
    need(cuts[0]==min(first))
    chain=[0]+[t-5 for t in cuts[1:]]+[cuts[-1]]
    need(len(set(chain))==1+len(cuts))
    return cuts,chain
def witness(tab,binary,sub,h,chain):
    # Choose for each smaller vertex one real corner and common initial y
    # which hide all larger options through this deadline.
    rows=[]
    for i,a in enumerate(chain[:-1]):
        for c,y in product(sub,(0,1)):
            lag,tag,row=tab[c,y,a]
            t=lag-h
            if a and a<=t:continue
            if all(b>t and char(tab[c,y,b][1],binary)!=char(tag,binary) for b in chain[i+1:]):
                rows.append(dict(smaller=a,corner=c,initial=y,deadline=t,
                         source=row,bigger=[tab[c,y,d][2]for d in chain[i+1:]]))
                break
        else:raise ValueError(('no witness',a,h,sub))
    return rows
def parts(items):
    # canonical set partitions
    if not items:yield ();return
    a,*rest=items
    for p in parts(tuple(rest)):
        yield ((a,),)+p
        for i in range(len(p)):
            yield p[:i]+((a,)+p[i],)+p[i+1:]
def bits(m,n):return (m**n-1).bit_length()
def compute(tab,binary):
    p=profiles(tab,binary)
    tables={}
    prices={}
    for sub in COVER:
        v=[]
        for h in range(100):
            cells,chain=price(p,sub,h)
            q=len(cells)+1
            prices[sub,h]=q
            if not v or v[-1]['price']!=q:
                v.append(dict(start=h,price=q,clique=chain,proof=witness(tab,binary,sub,h,chain)))
            else:need(v[-1]['price']==q)
            v[-1]['end']=h
            v[-1]['cuts']=cells
        tables[compact(sub)]=v
    family=sorted(set(parts(ALL)))
    need(len(family)==15)
    table=[]
    for h in range(100):
        opt=[]
        for k in (1,2,3,4):
            v,partition=min((max(prices[c,h]for c in grouping),grouping)
                    for grouping in family if len(grouping)<=k)
            opt.append(dict(price=v,groups=list(map(compact,partition))))
        if not table or opt!=table[-1]['options']:
            table.append(dict(start=h,options=opt))
        table[-1]['end']=h
    return dict(steps={str(c)+str(y):s for (c,y),s in p.items()},tariffs=tables,return_channel=table)
def run(write=False):
    tab=load()
    d={('binary'if b else'fine'):compute(tab,b)for b in [False,True]}
    if write:FILE.write_bytes(T.fifo.pack(d))
    need(FILE.read_bytes()==T.fifo.pack(d))
    return d
if __name__=='__main__':
    for name,r in run('--write'in sys.argv).items():
        print(name)
        for row in r['return_channel']:
            print(row['start'],row['end'],[v['price']for v in row['options']],[v['groups']for v in row['options'][1:3]])
