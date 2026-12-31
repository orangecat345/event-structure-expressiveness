"""Closed input prefixes at time t after the last request rise. No spy on
mode, simulator side effects, future duration/data, or receiver pins.
An initial X-sideband bit, where tested, is explicitly charged as advice.
"""
import json,sys
from collections import Counter,defaultdict,namedtuple
from itertools import combinations
from functools import lru_cache
import transfer as T
from meter import need
Path=namedtuple('Path','r head next deadline')
INF=10**9
FILE=T.fifo.EVIDENCE/'online.json'
LATE_END=2000
def timed(p):
    r=T.record(p)
    # All signals are observed from the prepared inputs, before the first rise.
    # Count a data edge at t=0 as visible then. No subsequent change if stable.
    flip=(r.bench=='pin'and r.mode==6)
    if flip:need(not p.skew and p.width==p.width1==2000 and r.x!=r.y)
    a=p.width-max(0,r.skew)
    b=p.width1+min(0,r.skew)
    edge=r.late if flip else INF
    timings=(a,b,edge)
    start=(r.corner,r.skew,r.x^int(flip),r.y)
    head=start+tuple(z if z<=0 else None for z in timings)
    due=p.lag if p.lag>=0 else LATE_END
    need((p.lag<0)==(r.answer=='M'))
    return Path(r,head,timings,due)
def history():
    return [timed(p)for p in T.fifo.load()if p.design=='raw']+[timed(p)for p in T.pins.load()]
def obs(x,t):
    return x.head,tuple(z if z<=t else None for z in x.next)
def ident(x):
    return (x.r.bench,x.r.corner,x.r.row)
def sep(a,b):
    if a.head!=b.head:return 0
    return min((min(x,y)for x,y in zip(a.next,b.next)if x!=y),default=INF)
def detail(a):
    return [*ident(a),a.r.skew,a.r.first,a.r.last,a.r.x,a.r.y,a.r.late,a.r.answer,a.deadline]
def target(a,binary):
    return '!'if binary and a.r.answer!='1'else a.r.answer
def collect(rows,binary):
    heads=defaultdict(list)
    for i,x in enumerate(rows):heads[x.head].append(i)
    y=[target(x,binary)for x in rows]
    pairs=[]
    for same in heads.values():
        for i,j in combinations(same,2):
            if y[i]==y[j]:continue
            a,b=rows[i],rows[j]
            t=sep(a,b)
            need(0<t<INF and obs(a,t-1)==obs(b,t-1)and obs(a,t)!=obs(b,t))
            pairs.append((min(a.deadline,b.deadline)-t,i,j,t))
    return pairs
def group(x,key):
    if key=='none':return None
    if key=='intent':return x.r.x
    if key=='changing':return x.r.late>0
    if key=='delay':return x.r.late
    raise KeyError(key)
def earliest(rows,pairs,key,binary):
    # tau_i is the latest first-disagreement time, over alternatives with
    # the same promised side information but a different required answer.
    tau=[0]*len(rows)
    for _,i,j,t in pairs:
        if group(rows[i],key)!=group(rows[j],key):continue
        tau[i]=max(tau[i],t);tau[j]=max(tau[j],t)
    def summary(idx):
        slack=[rows[i].deadline-tau[i]for i in idx]
        crit=min(idx,key=lambda i:rows[i].deadline-tau[i])
        err=[i for i in idx if tau[i]>=rows[i].deadline]
        return dict(max_tau=max(tau[i]for i in idx),min_lead=min(slack),
                   fail_strict=len(err),fail_labels=dict(Counter(rows[i].r.answer for i in err)),
                   at_zero=sum(tau[i]==0 for i in idx),critical=detail(rows[crit]))
    out=summary(range(len(rows)))
    out['corners']={c:summary([i for i,x in enumerate(rows)if x.r.corner==c])for c in T.REF}
    good=[i for i,x in enumerate(rows)if x.r.answer not in ('?','M')]
    out['conclusive']=summary(good)
    for slack,i,j,t in sorted(pairs):
        if group(rows[i],key)!=group(rows[j],key):continue
        need(min(min(x.deadline for x in rows),slack)==out['min_lead'])
        out['same_prefix_lead']=slack
        out['example']=[detail(rows[i]),detail(rows[j]),t]
        break
    # A separate verifier can read all completions of the earliest deciding prefix.
    dictionary={}
    for i,x in enumerate(rows):
        k=group(x,key),obs(x,tau[i])
        need(dictionary.setdefault(k,target(x,binary))==target(x,binary))
    return out,tau
def unrestricted(rows,pairs,binary,leads):
    # For each entire path, record the minimum slack for a different
    # deadline label to be demanded along that path.
    other=[{}for x in rows]
    for s,i,j,t in pairs:
        for u,v in ((i,j),(j,i)):
            y=target(rows[u],binary)
            score=rows[u].deadline-t
            if y not in other[v]or score<other[v][y][0]:
                other[v][y]=(score,u)
    event={}
    for j,d in enumerate(other):
        for k,(s,i)in enumerate(sorted(d.values())):
            event[k+2]=min(event.get(k+2,(INF,0)),(s+1,j))
    group=[]
    for h in leads:
        num=max([1]+[m for m,(start,j)in event.items()if h>=start])
        if group and group[-1]['price']==num:continue
        j=event[num][1]if num>1 else 0
        x=rows[j]
        chosen=[j]+[i for s,i in other[j].values()if s<h]
        need(len({target(rows[i],binary)for i in chosen})==num)
        for i in chosen:
            p=rows[i]
            need(obs(p,p.deadline-h)==obs(x,p.deadline-h))
        group.append(dict(lead=h,price=num,path=ident(x),lower=[detail(rows[i])for i in chosen]))
    return group
def solve(binary=False):
    rows=history()
    need(len(rows)==32296 and min(x.deadline for x in rows)==99)
    pairs=collect(rows,binary)
    d={}
    for k in ('none','intent','changing','delay'):
        out,tau=earliest(rows,pairs,k,binary)
        d[k]=out
    d['pairs']=len(pairs)
    d['unrestricted']=unrestricted(rows,pairs,binary,range(100))
    return d
def run(write=False):
    d={('binary'if b else 'fine'):solve(b)for b in [False,True]}
    if write:FILE.write_bytes(T.fifo.pack(d))
    need(FILE.read_bytes()==T.fifo.pack(d))
    return d
if __name__=='__main__':
    for k,r in run('--write'in sys.argv).items():
        print(k,r['pairs'])
        for i in ('none','intent','changing','delay'):
            x=r[i]
            print(i,x['max_tau'],x['min_lead'],x['fail_strict'],x['fail_labels'],x.get('example'))
        print(r['unrestricted'])
