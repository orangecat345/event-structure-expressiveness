"""Independent timed-trie verifier. Reconstruct *public* input events from
the archived records, group equal observations, and split only on an event.
Does not call the pair generator, graph colouring, or formula in alphabet.py.
"""
import sys,json
from collections import namedtuple,defaultdict,Counter
from itertools import product
from bisect import bisect_right
from functools import lru_cache
from meter import need
import transfer as T
F=T.fifo
C=F.CORNERS
Trace=namedtuple('Trace','corner bench row head events limit value change answer')
def rebuild(raw):
    pin=isinstance(raw,T.pins.Pin)
    ch=pin and raw.mode==6
    if ch:need(raw.skew==0)
    dt=raw.offset if ch else 0
    w=raw.width;v=raw.width1;s=raw.skew
    label=T.record(raw).answer
    limit=raw.lag if label!='M'else 2000
    need(limit>=99)
    start=(C.index(raw.corner),raw.x^int(ch),raw.y)
    events=[(0,'I+'),(w,'I-'),(s,'J+'),(s+v,'J-')]
    if ch:events.append((dt,'X'))
    events=sorted((t-max(0,s),sig)for t,sig in events)
    return Trace(start[0],'pin'if pin else'fifo',raw.row,(start,tuple(e for e in events if e[0]<=0)),
        tuple(e for e in events if e[0]>0),limit,raw.x,dt,label)
def traces():
    rows=[rebuild(r)for r in F.load()if r.design=='raw']+[rebuild(x)for x in T.pins.load()]
    need(len(rows)==32296)
    return rows
def group(rows,code):
    bins=defaultdict(list)
    for r in rows:bins[r.head,code(r)].append(r)
    return list(bins.values())
def prefix(r,t):
    return r.head,tuple(e for e in r.events if e[0]<=t)
def split(block):
    # A common edge which occurs identically in every row provides no split.
    streams=block
    j=0
    while True:
        first={x.events[j]if j<len(x.events)else None for x in streams}
        if len(first)>1:break
        need(None not in first,'entire trace ambiguous')
        j+=1
    t=min(e[0]for e in first if e)
    m=defaultdict(list)
    for x in streams:m[tuple(e for e in x.events[j:]if e[0]==t)].append(x)
    need(len(m)>1)
    return t,list(m.values())
def classify(observed,target):
    tau={}
    def visit(block,t):
        y=target(block[0])
        if all(target(r)==y for r in block):
            for r in block:tau[r]=t
            return
        next_t,parts=split(block)
        need(t<next_t)
        for part in parts:visit(part,next_t)
    for b in observed:visit(b,0)
    return tau
def common(tree,target,h):
    # Label the tree by the first *deadline* at which each answer must
    # become available. Get a usable encoder for each full record.
    messages={}
    def visit(block,paid):
        tags={target(x)for x in block}
        if len(tags)==1:next_time,kids=10**10,[]
        else:next_time,kids=split(block)
        due=sorted({target(r)for r in block if r.limit-h<next_time}-set(paid))
        seq=paid+due
        for r in block:
            if r.limit-h<next_time:messages[r]=seq.index(target(r))
        for kid in kids:visit(kid,seq)
    for node in tree:visit(node,[])
    sample=list(messages)
    result=classify(group(sample,messages.__getitem__),target)
    need(all(result[r]<=r.limit-h for r in sample))
    return max(messages.values())+1
def interval(hi,r,v):
    need(len(v)==r['price']-1 and v==sorted(set(v))and r['end']==hi)
def signal_cert(classes,idx,sub,r,target):
    lo=r['start'];hi=r['end'];p=r['price'];cuts=r['cuts']
    chain=r['clique']
    need(p==len(chain)==1+len(r['proof']) and chain==sorted(set(chain)) and chain[0]==0)
    interval(hi,r,cuts)
    count=0
    # For each smaller choice verify equality of observed prefixes
    # at one deadline with ALL larger options at the same corner.
    for i,line in enumerate(r['proof']):
        a=chain[i]
        c,y=line['corner'],line['initial']
        need(c in sub and a==line['smaller'])
        x=idx['pin',c,line['source']]
        need(x.change==a and x.limit-lo==line['deadline'] and x.head[0]==(c,y,y))
        need(len(line['bigger'])==len(chain)-i-1)
        for guess,n in zip(chain[i+1:],line['bigger']):
            b=idx['pin',c,n];t=x.limit-lo
            need(b.change==guess and b.limit==x.limit and prefix(b,t)==prefix(x,t))
            need(target(x)!=target(b)and (a==0 or a>t)and guess>t)
            count+=1
    # Reuse the simple coding rule on *all* input histories in that corner group.
    rows=[r for c in sub for r in classes[c]]
    tau=classify(group(rows,lambda a:bisect_right(cuts,a.change)),target)
    need(len(tau)==len(rows))
    need(all(tau[r]<=r.limit-hi for r in rows),sub,r['start'],hi)
    return len(rows),count
def stats(rows,tau):
    err=[x for x in rows if tau[x]>=x.limit]
    return dict(max_tau=max(tau[x]for x in rows),min_lead=min(x.limit-tau[x]for x in rows),
        fail_strict=len(err),fail_labels=dict(Counter(r.answer for r in err)),
        at_zero=sum(tau[x]==0 for x in rows))
def has(summary,cert):
    need(all(v==cert[k]for k,v in summary.items()),summary)
def pricing(table,h):
    q=[r['price']for r in table if r['start']<=h<=r['end']]
    need(len(q)==1);return q[0]
def advice(rows,classes,idx,study,target):
    blocked=group(rows,lambda r:0)
    for k,f in [('none',lambda r:0),('intent',lambda r:r.value),('changing',lambda r:r.change!=0),('delay',lambda r:r.change)]:
        tau=classify(group(rows,f),target)
        d=study[k]
        has(stats(rows,tau),d)
        for i,c in enumerate(C):has(stats(classes[i],tau),d['corners'][c])
        has(stats([r for r in rows if r.answer in '12D'],tau),d['conclusive'])
    tab=study['unrestricted']
    need(tab[0]['lead']==0)
    for j,t in enumerate(tab):
        start=t['lead'];end=tab[j+1]['lead']-1 if j+1<len(tab)else 99
        need(0<=start<=end and common(blocked,target,end)==t['price'])
        a,c,i=t['path']
        z=idx[a,C.index(c),i];tags=set()
        for a,c,i,*_ in t['lower']:
            r=idx[a,C.index(c),i]
            need(prefix(z,r.limit-start)==prefix(r,r.limit-start))
            tags.add(target(r))
        need(len(tags)==t['price'])
def audit():
    rows=traces();classes=defaultdict(list)
    for r in rows:classes[r.corner].append(r)
    idx={(r.bench,r.corner,r.row):r for r in rows}
    need(len(idx)==len(rows))
    # Check the same hidden stem can be instantiated at ANY common corner.
    # All y choices and delays have witnesses with stable, 2 ns requests.
    uniform=set()
    for r in rows:
        if r.bench!='pin':continue
        c=r.corner;y=r.head[0][-1]
        if r.head!=((c,y,y),((0,'I+'),(0,'J+'))):continue
        expected=((r.change,'X'),)if r.change else ()
        if r.events==expected+((2000,'I-'),(2000,'J-')):
            uniform.add((c,y,r.change))
    need(uniform==set(product(range(4),range(2),range(0,1201,5))))
    def read(file):return json.loads((F.EVIDENCE/(file+'.json')).read_bytes())
    prices=read('alphabet');pairwise=read('online');code=read('signals')
    total=Counter()
    for k in ('fine','binary'):
        def target(x):return x.answer if k=='fine'or x.answer=='1'else'!'
        advice(rows,classes,idx,pairwise[k],target)
        tar=prices[k]['tariffs']
        need(len(tar)==15)
        for s,table in tar.items():
            sub=tuple(map(int,s))
            need(sub==tuple(sorted(set(sub)))and sub)
            prev=0
            for r in table:
                need(prev==r['start']<=r['end']<=99)
                prev=r['end']+1
                n,m=signal_cert(classes,idx,sub,r,target)
                total['rows']+=n;total['lower_pairs']+=m;total['schedules']+=1
            need(prev==100)
            if len(sub)in (1,4):
                other=code[k]['shared'if len(sub)==4 else C[sub[0]]]
                for h in range(100):
                    need(pricing(table,h)==next(b['price']for b in other if b['lead']<=h<=b['through']))
        ret=prices[k]['return_channel']
        for h in range(100):
            r,=[t for t in ret if t['start']<=h<=t['end']]
            need(len(r['options'])==4)
            for choices,opt in enumerate(r['options'],1):
                G=opt['groups']
                need(len(G)<=choices and sorted(''.join(G))==list('0123'))
                def cost(groups):return max(pricing(tar[s],h)for s in groups)
                least=1000
                for v in product(range(choices),repeat=4):
                    groups=[''.join(str(j)for j in range(4)if v[j]==i)for i in set(v)]
                    least=min(least,cost(groups))
                need(least==cost(G)==opt['price'])
                total['feedback']+=1
    return dict(total,uniform=len(uniform))
if __name__=='__main__':print(audit())
