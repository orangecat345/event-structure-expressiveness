"""Optimal two-message binary code, S=160, all n>0.
Bob holds the Y widths and the request. He writes a prefix, Alice answers
with a packet-specific number of bits. Bob alone returns the Boolean result.
The only inputs to Alice are her X and the prefix. All arithmetic is exact.
"""
from dataclasses import dataclass
from itertools import product
from collections import Counter
from functools import lru_cache
import argparse,json
import spectrum as C
from spectrum import need

TRIT=(52,131,132)
def threshold(y,u,v,d):
    """The exact least X per lane. None means even unbounded X fails."""
    need(min(y)>0 and min(u,v,d)>=0)
    if min(y)<52 or v>min(y)+34 or d>C.latest(u,v):return None
    if not u:return tuple(132 if z<82 else 131 if z<131 else 52 for z in y)
    return tuple(max(u-33,52 if z>=131 else 132)for z in y)

def invert(t):
    """A query for a distinct non-empty column (V=D=0)."""
    if set(t)<=set(TRIT):
        return tuple({52:131,131:82,132:52}[x]for x in t),0,0,0
    p=min(t)
    if p>132:
        need(len(set(t))==1)
        return (131,)*len(t),p+33,0,0
    need(53<=p<=130 and set(t)<={p,132})
    return tuple(52 if x==132 else 131 for x in t),p+33,0,0

def columns(n,s=160):
    """For small n only. Threshold formulae and Packet do not use this list."""
    yield from product(TRIT,repeat=n)
    for p in range(53,min(s-33,130)+1):
        for word in product((p,132),repeat=n):
            if min(word)==p:yield word
    for p in range(133,s-33+1):yield (p,)*n

def number(n,s=160):
    need(n>0 and s>=0)
    return 3**n+min(78,max(0,s-85))*(2**n-1)+max(0,s-165)

def cost(n):return number(n).bit_length()

def top(n):
    """An upper set of 2^h-1 trit words, then an initial segment of length r."""
    size=3**n
    h=(size+1).bit_length()-1
    r=size-(2**h-1)
    return h,r

def partitions(n):
    """Cover [0,r) by aligned intervals with a fixed high-order prefix.
    Numeric trit order is increasing in every coordinate. Returns (start,dim).
    """
    _,r=top(n)
    offset=0
    for i in reversed(range(n)):
        block=3**i
        for j in range(r//block):
            yield offset,i
            offset+=block
        r%=block
    need(offset==top(n)[1])

def capacities(n):
    """Histogram by response length of trit blocks in the recursive solution."""
    hist=[]
    for j in range(n+1):
        k=Counter({top(j)[0]:1})
        for _,m in partitions(j):k.update(hist[m])
        hist.append(k)
    return hist

def binary(n):
    # Integer levels p=53..127. When every coordinate requires 132,
    # use the trit family instead, even if U>0.
    sizes=(62,13)if n==1 else (42,20,10,3)if n==2 else (64,8,2,1)
    low=53
    for w in sizes:
        yield low,low+w-1,C.bits(w*(2**n-1)+2)
        low+=w
    need(low==128)

def budget(hist):return sum(z<<j for j,z in hist.items())

@dataclass(frozen=True)
class Packet:
    kind:str
    # trit case [lo,hi] is the upper slice of one aligned subcube.
    # binary case [lo,hi] are the possible non-high thresholds.
    lo:int
    hi:int
    length:int

@lru_cache(None)
def alphabet(n):
    need(n>=1)
    h=capacities(n)
    total=h[-1].copy()
    for l,r,j in binary(n):total[j]+=1
    need(budget(total)<=1<<cost(n))
    return h,total

def trit_packet(n,z):
    """Map a numeric trit rank to its length and index among equal lengths."""
    sizes,_=alphabet(n)
    need(0<=z<3**n)
    a=n
    while z%3**a<top(a)[1]:
        z0=z%3**a
        a=next(k for b,k in partitions(a)if b<=z0<b+3**k)
    target=top(a)[0]
    rank=0
    while True:
        h,r=top(n)
        if z>=r:
            need(h==target)
            return target,rank
        if h==target:rank+=1
        for b,k in partitions(n):
            if z<b+3**k:
                n=k;z-=b;break
            rank+=sizes[k][target]

def packet(n,h,rank):
    """Inverse address. The recursion does not materialise all 3^n words."""
    sizes,total=alphabet(n)
    need(0<=rank<total[h])
    if rank>=sizes[n][h]:
        rank-=sizes[n][h]
        return [Packet('binary',l,r,h)for l,r,j in binary(n)if j==h][rank]
    offset=0
    while True:
        top_h,r=top(n)
        if h==top_h:
            if not rank:return Packet('trit',offset+r,offset+3**n-1,h)
            rank-=1
        for b,k in partitions(n):
            if rank<sizes[k][h]:
                offset+=b;n=k;break
            rank-=sizes[k][h]

def address(t):
    n=len(t)
    if set(t)<=set(TRIT):
        return trit_packet(n,C.digits([TRIT.index(w)for w in t],3))
    m=min(t)
    need(53<=m<=127 and set(t)<={m,132})
    sizes,total=alphabet(n)
    prev=Counter()
    for lo,hi,h in binary(n):
        if lo<=m<=hi:return h,sizes[n][h]+prev[h]
        prev[h]+=1
    raise ValueError(t)

def base(n,h):
    _,total=alphabet(n)
    return sum(z<<j for j,z in total.items()if j>h)

def send(n,t):
    """Bob's prefix identifies a packet. The suffix size is fixed by that prefix."""
    if t is None:t=(52,)*n
    h,k=address(t)
    i=(base(n,h)>>h)+k
    length=cost(n)-h
    return format(i,'0%db'%length)if length else ''

def receive(n,s):
    h=cost(n)-len(s)
    need(h>=0 and set(s)<={'0','1'})
    rank=int(s or '0',2)-(base(n,h)>>h)
    return packet(n,h,rank)

def compress(x,s):
    n=len(x)
    a=receive(n,s)
    if a.kind=='trit':
        z=C.digits([C.left(u)for u in x],3)
        if min(x)<52:m=0
        else:
            # Fixed prefix demands are at the digits where lo and hi agree
            # outside the active subcube. h uniquely determines the dimension.
            r=next(d for d in range(n+1)if top(d)[0]==a.length)
            f=3**r
            ok=all(u>=v for u,v in zip(C.unpack(z//f,n-r,3),C.unpack(a.lo//f,n-r,3)))
            hi=z%f+a.lo//f*f
            m=hi-a.lo+1 if ok and hi>=a.lo else 0
    else:
        t=min(min(x),a.hi)
        mask=C.digits([int(u>=132)for u in x],2)
        unit=(1<<n)-1
        m=0 if t<a.lo else 1 if mask==unit else 2+(t-a.lo)*unit+mask
    need(0<=m<2**a.length)
    return format(m,'0%db'%a.length)

def respond(n,t,s,reply):
    if t is None:return False
    a=receive(n,s);m=int(reply,2)
    need(len(reply)==a.length)
    if m==0:return False
    if a.kind=='trit':
        z=a.lo+m-1
        need(z<=a.hi)
        return all(TRIT[b]>=w for b,w in zip(C.unpack(z,n,3),t))
    if m==1:return True
    q,mask=divmod(m-2,(1<<n)-1)
    return a.lo+q>=min(t)and all(w<132 or (mask>>i)&1 for i,w in enumerate(t))

def talk(x,y,u,v,d):
    n=len(x);need(n==len(y)>0 and min(x)>0 and 0<=u<=160)
    t=threshold(y,u,v,d)
    s=send(n,t)
    w=compress(x,s)
    ans=respond(n,t,s,w)
    need(len(s)+len(w)==cost(n) and ans==C.request(x,y,u,v,d))
    return dict(n=n,threshold=t,query=s,reply=w,answer=ans,cost=cost(n))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--x',nargs='+',type=int,required=True)
    p.add_argument('--y',nargs='+',type=int,required=True)
    p.add_argument('--ask',nargs=3,type=int,metavar=('U','V','D'),required=True)
    q=p.parse_args()
    print(json.dumps(talk(q.x,q.y,*q.ask),indent=2))
