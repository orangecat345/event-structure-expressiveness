"""Proof-producing comparison budgets under an absolute reading error eps.
Each row permits independent deviations of gap, pulse, and lateness in
[-eps,+eps]. The context and the reference width B are exact.
"""
from fractions import Fraction as F
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product,combinations
import json,sys,lzma
import transfer as T
from meter import train,gaps,need
from sensors import select,result,AXES,address

FILE=T.fifo.EVIDENCE/'precision.json.xz'
LIMIT=F(5,2)
TYPES=('absolute','scaled','mixed')
def base(rows,k,binary):
    sub=[r for r in rows if select(r,k)and(k!='gap'or r.bench=='fifo')]
    points=[(x.context,getattr(x,k),result(x,binary))for x in sub]
    lookup={(c,g):x for (c,g,z),x in zip(points,sub)}
    active={}
    for l,r,ctx,y,z in gaps(points)[1]:
        a,b=lookup[ctx,l],lookup[ctx,r]
        if k=='gap'and ctx[1]!=-1:continue
        if k=='pulse'and ctx[1]!=0 and not(ctx[1]==1 and l==125 and r==130):continue
        B=T.REF[a.corner]
        active.setdefault((l,r,B),(a,b))
    return list(active.values())
def demands(rows,k,binary):
    return gaps([(address(r,k),getattr(r,k),result(r,binary))for r in rows if select(r,k)])[1]
def scale(ctx):
    return T.REF[ctx if type(ctx)==str else ctx[0]]
def interval(a,b,B,norm,eps):
    z=B if norm else 1
    return ((a+eps)/z,(b-eps)/z)
def upper(oblig,norm,eps):
    D={}
    for l,r,ctx,*_ in oblig:
        B=scale(ctx)
        D[(l,r,B)]=interval(l,r,B,norm,eps)
    groups=[]
    for key,(a,b) in sorted(D.items(),key=lambda x:(x[1][1],x[1][0])):
        need(a<b)
        if not groups or groups[-1][0]<=a:groups.append((b,[]))
        groups[-1][1].append(key)
    return [v for t,v in groups]
def max_pack(pairs,types,eps):
    domains=[]
    for x,y in pairs:
        B=T.REF[x.corner];covered={}
        for k,norm in product(AXES,types):
            a,b=sorted((getattr(x,k),getattr(y,k)))
            if a+eps<b-eps:covered[k,norm]=interval(a,b,B,norm,eps)
        need(covered)
        domains.append(covered)
    def meet(s,t):
        return any(max(s[p][0],t[p][0])<min(s[p][1],t[p][1])for p in s.keys()&t.keys())
    adj=[sum(1<<i for i,t in enumerate(domains)if meet(s,t))for s in domains]
    @lru_cache(None)
    def rec(b):
        if not b:return ()
        h=b&-b;k=h.bit_length()-1
        return max((k,)+rec(b&~adj[k]),rec(b^h),key=len)
    return [pairs[k]for k in rec((1<<len(adj))-1)]
def obligations(rows,binary):
    return {k:demands(rows,k,binary)for k in AXES}
def periods(oblig,modes):
    # A change needs a left endpoint to cross a right endpoint.
    t={F(0),LIMIT}
    for k,obs in oblig.items():
        if k=='gap':continue
        for norm in modes:
            for a,b in product(obs,repeat=2):
                l=a[0];r=b[1]
                x=scale(a[2])if norm else 1
                y=scale(b[2])if norm else 1
                d=F(r*x-l*y,x+y)
                if 0<d<LIMIT:t.add(d)
    costs=[]
    for d in sorted(t):
        if d>=LIMIT:continue
        cnt=[min((len(upper(obs,n,d)),n)for n in modes)for obs in oblig.values()]
        if not costs or costs[-1][1]!=cnt:costs.append((d,cnt))
    return [(a,costs[i+1][0]if i+1<len(costs)else LIMIT,c)for i,(a,c)in enumerate(costs)]
def make_cuts(obs,norm,lo,hi,n):
    # The last open endpoint can touch, since every eps is strictly smaller.
    groups=upper(obs,norm,(lo+hi)/2)
    need(len(groups)==n)
    cuts=[]
    for group in groups:
        intervals=[interval(a,b,z,norm,hi)for a,b,z in group]
        left=max(x for x,y in intervals);right=min(y for x,y in intervals)
        need(left<=right,(left,right),group,lo,hi)
        cuts.append((left+right)/2)
    need(len(cuts)==len(set(cuts)))
    return dict(scaled=norm,tests=list(map(str,sorted(cuts))))
def id0(x):return (x.bench,x.corner,x.row)
def make(rows,binary,kind):
    obs=obligations(rows,binary)
    modes={'scaled':[True],'absolute':[False],'mixed':[False,True]}[kind]
    pairs={k:base(rows,k,binary)for k in AXES}
    proofs=[]
    for a,b,counts in periods(obs,modes):
        w=[];bank={}
        for (k,v),(n,norm) in zip(obs.items(),counts):
            pack=max_pack(pairs[k],modes,a)
            need(len(pack)==n,'insufficient packing',kind,binary,a,b,k,len(pack),n)
            w.extend(pack)
            bank[k]=make_cuts(v,norm,a,b,n)
        need(len(max_pack(w,modes,a))==len(w),'cross-coordinate overlap')
        proofs.append(dict(start=str(a),stop=str(b),prices=[n for n,z in counts],bank=bank,
                           dual=[[id0(x),id0(y)]for x,y in w]))
    return proofs
def infeasible(rows,binary):
    p=next(x for x in rows if x.bench=='pin'and x.corner==T.fifo.CORNERS[0]and x.mode==5 and
           not x.skew and x.pulse==(130 if binary else 75))
    q=next(x for x in rows if x.context==p.context and x.bench=='pin'and x.mode==5 and x.pulse==p.pulse+5)
    need({p.gap,q.gap,p.late,q.late}=={0} and result(p,binary)!=result(q,binary))
    return (id0(p),id0(q))
def build():
    rows=T.load()
    return {('binary'if b else 'fine'):dict(impossible=infeasible(rows,b),
       **{k:make(rows,b,k)for k in TYPES})for b in (False,True)}
def run(write=False):
    d=build()
    p=T.fifo.pack(d)
    if write:FILE.write_bytes(lzma.compress(p))
    need(lzma.decompress(FILE.read_bytes())==p)
    return d
if __name__=='__main__':
    for k,r in run('--write'in sys.argv).items():
        for n in TYPES:print(k,n,[(s['start'],sum(s['prices']))for s in r[n]])
