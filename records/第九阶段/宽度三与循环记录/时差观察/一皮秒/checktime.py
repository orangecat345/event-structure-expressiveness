"""Verify deadline certificates against *all* pinned traces independently.
The upper check directly compares the prefix at each distinct deadline.
There is no use of monotone changes or of the price formula in this check.
"""
from itertools import product
from collections import Counter,defaultdict
from bisect import bisect_right
import json,sys
import readout as A
from readout import R,T,P,E,need
import prefixcheck as pc
C=R.CORNERS
def readrows():
    z=pc.traces()
    for kind in ('pin','fifo'):
        _,raw=A.stored(kind)
        for (j,c,d),rows in raw.items():
            if d!='raw':continue
            for p in rows:
                if j!='skew1':
                    z.append(pc.rebuild(p)._replace(bench=j))
                else:
                    lead0=-max(0,p.skew)
                    lead1=min(0,p.skew)
                    fall=((lead0+p.width,'I-'),(lead1+p.width1,'J-'))
                    start=tuple(sorted([(lead0,'I+'),(lead1,'J+')]+[e for e in fall if e[0]<=0]))
                    rest=tuple(sorted(e for e in fall if e[0]>0))
                    head=(C.index(p.corner),p.x,p.y)
                    z.append(pc.Trace(head[0],j,p.row,(head,start),rest,p.lag,p.x,0,R.cls(p)))
    return z
def demanding(z,answer):
    group=defaultdict(list)
    for x in z:group[x.head].append(x)
    out=defaultdict(list)
    for a in group.values():
        if len({answer(x)for x in a})>1:out[a[0].corner].append(a)
    return out
def testword(block,answer,h,code):
    # At the earliest ambiguous deadline on this path no irreversible
    # decoder can produce a different result on the same observations.
    for end in set(x.limit for x in block):
        table={}
        t=end-h
        need(t>=0)
        for x in block:
            if x.limit!=end:continue
            key=code(x),tuple(e for e in x.events if e[0]<=t)
            need(table.setdefault(key,answer(x))==answer(x),'due conflict',end,h,x)
        for x in block:
            if x.limit==end:continue
            key=code(x),tuple(e for e in x.events if e[0]<=t)
            need(key not in table or table[key]==answer(x),'other conflict',end,h,x)
def check_prices(tab,inp,idx,answer,rows):
    effects=Counter()
    for name,info in tab.items():
        sub=tuple(map(int,name))
        need(len(sub)>0 and tuple(sorted(set(sub)))==sub)
        old_end=-1
        for item in info:
            lo=item['start'];hi=item['end']
            need(lo==old_end+1 and lo<=hi<=96)
            old_end=hi
            w=item['clique'];u=item['cuts']
            need(w==sorted(set(w))and u==sorted(set(u))and w[0]==0 and
                len(w)==len(u)+1==item['price']==len(item['proof'])+1)
            for i,pr in enumerate(item['proof']):
                c=pr['corner'];y=pr['initial']
                need(c in sub)
                a=idx['late1',c,pr['source']]
                need(a.change==w[i]==pr['smaller'])
                need(pr['deadline']==a.limit-lo)
                need(len(pr['bigger'])==len(w)-1-i)
                x0=pc.prefix(a,a.limit-lo)
                need(x0==(((c,y,y),((0,'I+'),(0,'J+'))),()))
                for d,j in zip(w[i+1:],pr['bigger']):
                    b=idx['late1',c,j]
                    need(a.limit==b.limit and pc.prefix(b,b.limit-lo)==x0)
                    need(d==b.change and answer(a)!=answer(b))
                    effects['clique_edges']+=1
            # The lower bound was paid at lo, this explicit bank works at hi.
            for c in sub:
                effects['observations_including_trivial']+=rows[c]
                for a in inp[c]:
                    testword(a,answer,hi,lambda r:bisect_right(u,r.change))
                    effects['observations_mixed_heads']+=len(a)
            effects['regions']+=1
        need(old_end==96)
    need(len(tab)==15)
    return effects
def feedback(tab,result):
    n=0
    for h in range(97):
        def price(i):
            group=''.join(str(b)for b in range(4)if i>>b&1)
            r,=[r for r in tab[group]if r['start']<=h<=r['end']]
            return r['price']
        costs={s:price(s)for s in range(1,16)}
        best={**costs,0:0}
        selected,=[t for t in result if t['start']<=h<=t['end']]
        need(len(selected['options'])==4)
        for k,r in enumerate(selected['options'],1):
            need(0<len(r['groups'])<=k and sorted(''.join(r['groups']))==list('0123'))
            supplied=max(costs[sum(1<<int(x)for x in a)]for a in r['groups'])
            need(best[15]==r['price']==supplied)
            best={s:min(max(best[s^t],costs[t])for t in costs if (t&s)==t)for s in costs}|{0:0}
            n+=1
    return n
def timely(mixed,answer,data,totals):
    # Independent per-history earliest times by refining public streams
    # at their first different event, without lexicographic sorting.
    res={}
    for name,token in [('none',lambda x:0),('intent',lambda x:x.value),
                ('changing',lambda x:int(x.change>0)),('delay',lambda x:x.change)]:
        lags={};unknown=Counter();imin=10**9;imax=0;zero=totals
        for c in mixed:
            for block in mixed[c]:
                # Each subproblem is a set of equal observations at the current time.
                active=[(0,block)]
                while active:
                    t,l=active.pop()
                    labels={answer(x)for x in l}
                    if len(labels)==1:
                        for x in l:lags[x]=t
                        continue
                    if t==0 and len({token(x)for x in l})>1:
                        m=defaultdict(list)
                        for x in l:m[token(x)].append(x)
                        active.extend((0,sub)for sub in m.values())
                        continue
                    # Find the earliest nonuniform prefix by checking against
                    # a common reference. Long equal suffixes require no scan grid.
                    base=l[0].events
                    same=min(len(x.events)for x in l)
                    i=0
                    while i<same and all(x.events[i]==base[i]for x in l):i+=1
                    nt=min(x.events[i][0] for x in l if len(x.events)>i)
                    need(nt>t)
                    parts=defaultdict(list)
                    for x in l:parts[tuple(e for e in x.events if e[0]==nt)].append(x)
                    need(len(parts)>1)
                    active.extend((nt,sub)for sub in parts.values())
        for x,t in lags.items():
            if t:zero-=1
            if t>=x.limit:unknown[x.answer]+=1
            imin=min(imin,x.limit-t);imax=max(imax,t)
        obs=dict(max_tau=imax,min_lead=min(96,imin),at_zero=zero,fail_strict=sum(unknown.values()),fail_labels=dict(unknown))
        need(all(data[name][k]==v for k,v in obs.items()),name,obs)
        res[name]=obs
    return res
def audit():
    rows=readrows()
    idx={(r.bench,r.corner,r.row):r for r in rows}
    need(len(rows)==len(idx)==145240 and min(r.limit for r in rows)==96)
    profiles=set()
    for (kind,c,n),r in idx.items():
        if kind!='late1':continue
        y=r.head[0][2]
        if r.head!=((c,y,y),((0,'I+'),(0,'J+'))):continue
        expected=(((r.change,'X'),)if r.change else())+((2000,'I-'),(2000,'J-'))
        if r.events==expected:profiles.add((c,y,r.change))
    need(profiles==set(product(range(4),range(2),range(1201))))
    cert=json.loads((E/'prices.json').read_bytes())
    need(cert['history']==len(rows) and cert['uniform']==len(profiles))
    costs=Counter();found={}
    lens=Counter(r.corner for r in rows)
    for binary in (False,True):
        task='binary'if binary else'fine'
        raw=cert['results'][task]
        def answer(r):return '!'if binary and r.answer!='1'else r.answer
        mixed=demanding(rows,answer)
        costs.update(check_prices(raw['prices'],mixed,idx,answer,lens))
        costs['feedback']+=feedback(raw['prices'],raw['feedback'])
        found[task]=timely(mixed,answer,raw['early'],len(rows))
        # Unlimited advance knowledge. A three-symbol code at the strictest
        # lead is matched by three records at the same prefix at h=0.
        if not binary:
            for records in mixed.values():
                for block in records:
                    testword(block,answer,96,lambda x:1 if x.answer=='?'else 2 if x.answer=='D'else 0)
            w=[idx['late1',0,n]for n in (4,4+603*4+2,4+604*4+2)]
            need({r.answer for r in w}=={'1','?','D'} and len({pc.prefix(r,601)for r in w})==1
                 and all(r.limit==601 for r in w))
    return dict(price=dict(costs),earliest=found,common_signals=len(profiles))
if __name__=='__main__':print(audit())
