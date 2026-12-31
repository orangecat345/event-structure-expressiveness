"""Advance messages on the new grid and the union of experiments.
Prices by closed form, verified without reusing the formula on the larger domain.
"""
from collections import Counter,defaultdict
from itertools import product,combinations
from bisect import bisect_right
import sys,json
import readout as A
from readout import R,T,P,need,E
import alphabet as alg, prefixcheck as pc
C=alg.CORNERS
G=tuple(range(1201))
LOCK=E/'prices.json'
def table(rows):
    tab={}
    for c,k in enumerate(C):
        for p in rows['late1',k,'raw']:
            if p.mode==1 and p.x==p.y:d=0
            elif p.mode==6 and p.offset and p.x!=p.y:d=p.offset
            else:continue
            need(not p.skew and p.width==p.width1==2000)
            obs=pc.rebuild(p)
            need(obs.head==((c,p.y,p.y),((0,'I+'),(0,'J+'))))
            need(obs.events==(((d,'X'),) if d else())+((2000,'I-'),(2000,'J-')))
            key=(c,p.y,d)
            need(key not in tab)
            tab[key]=p.lag,obs.answer,p.row
    need(set(tab)==set(product(range(4),range(2),G)))
    return tab
def profiles(tab,b):
    out={}
    for c,y in product(range(4),range(2)):
        lags={tab[c,y,d][0]for d in G}
        need(len(lags)==1)
        seq=[]
        for d in G:
            val=alg.char(tab[c,y,d][1],b)
            if not seq or seq[-1][1]!=val:seq.append((d,val))
        need([v for d,v in seq]==(['1','!']if b else['1','?','D']))
        out[c,y]=lags.pop(),[d for d,v in seq[1:]]
    return out
def calc(profile,sub,h):
    first=[];steps=set()
    for c,y in product(sub,(0,1)):
        lag,points=profile[c,y]
        hidden=lag-h+1
        need(1<=hidden<=1200)
        first.append(max(points[0],hidden))
        steps.update(a for a in points if a>hidden)
    points=sorted(steps|{min(first)})
    clique=[0]+[t-1 for t in points[1:]]+[G[-1]]
    need(len(set(clique))==len(points)+1)
    return points,clique
def newprice(tab,b):
    profile=profiles(tab,b)
    schedules={}
    costs={}
    for sub in alg.COVER:
        s=[]
        for h in range(97):
            cuts,chain=calc(profile,sub,h)
            costs[sub,h]=len(chain)
            if not s or s[-1]['price']!=len(chain):
                s.append(dict(start=h,price=len(chain),clique=chain,
                    proof=alg.witness(tab,b,sub,h,chain)))
            s[-1]['end']=h
            s[-1]['cuts']=cuts
        schedules[alg.compact(sub)]=s
    ret=[]
    for h in range(97):
        choices=[]
        for n in (1,2,3,4):
            price,group=min((max(costs[t,h]for t in p),p)for p in alg.parts(alg.ALL)if len(p)<=n)
            choices.append(dict(price=price,groups=list(map(alg.compact,group))))
        if not ret or choices!=ret[-1]['options']:ret.append(dict(start=h,options=choices))
        ret[-1]['end']=h
    return dict(prices=schedules,steps={f'{c}{y}':v for (c,y),v in profile.items()},feedback=ret)
def loadall(pinonly=False):
    rows={}
    for kind in (['pin']if pinonly else ['pin','fifo']):
        _,data=A.stored(kind)
        rows.update(data)
    return rows
def raw(rows):
    history=pc.traces()
    for (j,c,d),z in sorted(rows.items()):
        if d!='raw':continue
        for a in z:
            if j=='skew1':
                s=a.skew
                t=max(0,s)
                events=sorted((v-t,k)for v,k in [(0,'I+'),(s,'J+'),(a.width,'I-'),(s+a.width1,'J-')])
                head=((C.index(c),a.x,a.y),tuple(e for e in events if e[0]<=0))
                history.append(pc.Trace(C.index(c),j,a.row,head,tuple(e for e in events if e[0]>0),
                    a.lag,a.x,0,R.cls(a)))
            else:history.append(pc.rebuild(a)._replace(bench=j))
    return history
def closest(histories,notice,target):
    # Sort complete words with a late sentinel. Every closed timed prefix
    # corresponds to one contiguous interval in this order. For each run of
    # identical labels only its two outside neighbours can be hardest to tell.
    stop=((10**8,'~'),)
    groups=defaultdict(list)
    for r in histories:groups[r.head,notice(r)].append(r)
    tau={}
    def when(x,y):
        for a,b in zip(x.events+stop,y.events+stop):
            if a!=b:return min(a[0],b[0])
        raise AssertionError(('same complete observations',x,y))
    for block in groups.values():
        block.sort(key=lambda x:x.events+stop)
        l=0
        while l<len(block):
            r=l+1;label=target(block[l])
            while r<len(block)and target(block[r])==label:r+=1
            for i in range(l,r):
                item=block[i]
                tau[item]=max(when(item,block[l-1])if l>0 else 0,
                    when(item,block[r])if r<len(block)else 0)
            l=r
    return tau
def summarize(history,binary):
    def target(x):return alg.char(x.answer,binary)
    d={}
    for k,f in [('none',lambda r:0),('intent',lambda r:r.value),
         ('changing',lambda r:r.change!=0),('delay',lambda r:r.change)]:
        tau=closest(history,f,target)
        need(len(tau)==len(history) and min(x.limit for x in history)==(96 if len(history)>121224 else 99))
        z=pc.stats(history,tau)
        z['by_corner']={}
        for i,c in enumerate(C):
            sub=[r for r in history if r.corner==i]
            z['by_corner'][c]=pc.stats(sub,tau)
        z['critical']=[list(x)for x in history if x.limit-tau[x]==z['min_lead']][:2]
        d[k]=z
    return d
def make(rows):
    tab=table(rows)
    history=raw(rows)
    result={}
    for binary in [False,True]:
        k='binary'if binary else'fine'
        d=result[k]=newprice(tab,binary)
        d['early']=summarize(history,binary)
    return dict(history=len(history),uniform=len(tab),results=result)
def run(write=False):
    d=make(loadall())
    if write:LOCK.write_bytes(R.pack(d))
    need(LOCK.read_bytes()==R.pack(d))
    return d
if __name__=='__main__':
    if 'pin'in sys.argv:d=make(loadall(True))
    else:d=run('--write'in sys.argv)
    print(d['history'])
    for k,z in d['results'].items():
        print(k,z['steps'])
        print([(u['start'],[v['price']for v in u['options']])for u in z['feedback']])
        for a,x in z['early'].items():print(a,x['min_lead'],x['fail_strict'],x['max_tau'])
