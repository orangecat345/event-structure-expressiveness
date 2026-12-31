"""Constructive host-side 55-bit addressing of a permutation-closed
library. Only the configuration is decoded. A request is not encoded.
No table containing 10^16 labelled words is stored.
"""
from bisect import bisect_right
from itertools import accumulate
from random import Random
from check40 import data, hard, inc, fit, mprice, need, pairs, product, select
LIB=tuple(data())
OFF=[0,*accumulate(map(mprice,LIB))]
SIZE=OFF[-1]
WIDTH=(SIZE-1).bit_length()
def ids(req):
    v=tuple(pairs.index(e)for e in req)
    need(len(v)==40,'need 40 pairs from 01 02 03 12 13 23')
    return v
def compatible(h,c):
    return (all(c[i]<=sum(x for x,e in zip(h,inc)if i in e)for i in range(4))
            and all(c[i]+c[j]>=x for (i,j),x in zip(inc,h)))
def assignment(v,c):
    # Match an occurrence to a specific numbered slot. A new occurrence
    # may reroute several old ones down an augmenting path.
    slots=[j for j,x in enumerate(c)for _ in range(x)]
    owner=[-1]*len(slots)
    paths=[tuple(k for k,u in enumerate(slots)if u in e)for e in inc]
    def free(i,seen):
        for k in paths[v[i]]:
            if k in seen:continue
            seen.add(k)
            if owner[k]<0 or free(owner[k],seen):
                owner[k]=i
                return True
        return False
    for i in range(len(v)):need(free(i,set()),'no perfect matching')
    need(sorted(owner)==list(range(len(v))))
    word=[None]*len(v)
    for i,j in zip(owner,slots):
        need(j in inc[v[i]])
        word[i]=str(j)
    return ''.join(word)
def in_orbit(word,c):
    rank=0;left=list(c);size=mprice(c);n=sum(c)
    need(len(word)==n)
    for x in word:
        j='0123'.index(x);need(left[j]>0)
        rank+=size*sum(left[:j])//n
        size=size*left[j]//n
        left[j]-=1;n-=1
    need(size==1)
    return rank
def unrank(r,c):
    left=list(c);size=mprice(c);word=''
    need(0<=r<size)
    for n in range(sum(c),0,-1):
        for j,k in enumerate(left):
            b=size*k//n
            if r<b:
                left[j]-=1;size=b;word+=str(j)
                break
            r-=b
    need(r==0 and not any(left))
    return word
def rank(word):
    t=tuple(word.count(x)for x in '0123')
    i=LIB.index(t)
    return OFF[i]+in_orbit(word,t)
def decode(value):
    need(type(value)is int and 0<=value<SIZE,'unassigned address')
    i=bisect_right(OFF,value)-1
    return unrank(value-OFF[i],LIB[i])
def encode(req):
    v=ids(req)
    h=tuple(v.count(j)for j in range(6))
    for i,c in enumerate(LIB):
        if compatible(h,c):
            w=assignment(v,c)
            return OFF[i]+in_orbit(w,c)
    raise ValueError('catalogue incomplete')
def test():
    need(len(LIB)==112 and WIDTH==55)
    gen=Random(710440)
    starts=[]
    for i,c in enumerate(LIB):
        for r in (OFF[i],OFF[i+1]-1,(OFF[i]+OFF[i+1])//2):
            w=decode(r);need(rank(w)==r and tuple(w.count(j)for j in '0123')==c)
            starts.append(r)
    for bad in (-1,SIZE,2**55-1,None,True,'0'):
        try:decode(bad)
        except ValueError:continue
        raise ValueError('accepted',bad)
    for bad in (['01']*39,['01']*41,['33']*40):
        try:encode(bad)
        except ValueError:continue
        raise ValueError('accepted',bad)
    rows=[]
    for h in list(hard)+[tuple(40*int(j==i)for j in range(6))for i in range(6)]:
        v=[p for p,w in zip(pairs,h)for _ in range(w)]
        rows.append(v[:]);gen.shuffle(v);rows.append(v)
    for _ in range(512):
        rows.append(gen.choices(pairs,k=40))
    example=None
    for row in rows:
        x=encode(row);w=decode(x)
        need(0<=x<2**55 and x==rank(w) and all(j in p for p,j in zip(row,w)))
        if example is None:example=dict(demand=hard[0],index=x,bits=f'{x:055b}',word=w)
    # Exhaustively compare with the explicit lexicographic order at n=6.
    groups={}
    for s in product('0123',repeat=6):
        a=''.join(s)
        groups.setdefault(tuple(a.count(i)for i in '0123'),[]).append(a)
    for c,g in groups.items():
        for i,s in enumerate(g):
            need(i==in_orbit(s,c) and unrank(i,c)==s)
    return dict(size=SIZE,width=WIDTH,invalid=(1<<WIDTH)-SIZE,addresses=len(starts),
                tests=len(rows),small=sum(map(len,groups.values())),example=example)
if __name__=='__main__':
    import sys
    if len(sys.argv)==1:print(test())
    elif len(sys.argv)==2:print(decode(int(sys.argv[1],0)))
    else:
        v=encode(sys.argv[1:])
        print(v,f'{v:055b}',decode(v))
