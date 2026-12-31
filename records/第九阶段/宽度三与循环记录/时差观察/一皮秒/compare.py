"""Matched-input comparison, independent first-edge metric, and combinations.
Counts are per raw trial, not a probability.  'clean' excludes X and timing
warnings; 'pass' additionally requires every monitored contract predicate.
"""
import json,sys
from collections import Counter,defaultdict
from joint import C,M,E,R,need,identifier,getseries,JOBS,EXPECTED
ALL=JOBS+('fifo',)
FILE=E/'crossbench.json'
def dirty(p):return bool(p.unknown or p.warnings)
def bad(p):return bool(p.bad or p.warnings)
def outcome(p):
    if dirty(p):
        return '?' if p.unknown and p.warnings else 'X'if p.unknown else 'W'
    if not bad(p):
        need(p.rises==p.falls==1 and not p.protocol)
        if hasattr(p,'fire'):need(p.takes==p.outputs==p.returns==1)
        else:need(p.toggle==p.sample==1)
        return '1'
    if p.protocol:return 'P'
    if not p.rises:return 'M'
    if p.rises==2:
        if hasattr(p,'fire'):return '2' if p.takes==p.outputs==p.returns==2 else 'O'
        return '2'if p.toggle==2 else'O'
    if not hasattr(p,'fire'):
        if not p.sample and p.toggle==1:return 'D'
        return 'T'if p.toggle!=1 else 'O'
    return 'O'
def span(p):return p.lag,p.high,p.lag2,p.high2
def intervals(values):
    ans=[]
    for n,k in values:
        if ans and ans[-1][1]==n-1 and ans[-1][2]==k:ans[-1][1]=n
        else:ans.append([n,n,k])
    return ans
def example(j,p,q):
    return dict(number=p.row,j=j,match=p._asdict(),fifo=q._asdict(),pin_label=outcome(p),fifo_label=outcome(q))
def samples(job,z):
    t=Counter(outcome(r)for r in z)
    need(sum(t.values())==EXPECTED)
    l=[r.lag for r in z if not bad(r)]
    w=[r.high for r in z if not bad(r)]
    return dict(labels=t,fail=sum(bad(r)for r in z),warn=sum(bool(r.warnings)for r in z),unknown=sum(bool(r.unknown)for r in z),min_high=min(w,default=None),max_lag=max(l,default=None))
def one(c,i,z):
    group={job:z[i,job]for job in ALL}
    summary={job:samples(job,l)for job,l in group.items()}
    transitions=Counter();pick={};diff=Counter();words=defaultdict(list)
    controls=Counter();first={};flips=Counter();erroneous={}
    for n,(p,a,b,r,q)in enumerate(zip(*(group[job]for job in ALL)),1):
        j,x,y=identifier(n)
        assert n==p.row==a.row==b.row==r.row==q.row
        need((p.x,p.y,p.s,p.w0,p.w1)==(q.x,q.y,q.s,q.w0,q.w1))
        pa=outcome(p);qb=outcome(q)
        pair=pa+qb;transitions[pair]+=1
        if x==0 and y==1:
            for k,t in zip(ALL,(p,a,b,r,q)):
                words[k].append((j,outcome(t)))
        if pair not in pick or ((x!=0 or y!=1),abs(j),-j)<pick[pair][0]:
            pick[pair]=(((x!=0 or y!=1),abs(j),-j),example(j,p,q))
        for name,different in [('label',pa!=qb),('pass',bad(p)!=bad(q)),('count',p.rises!=q.rises),
            ('first_rise',p.lag!=q.lag),('first_interval',span(p)[:2]!=span(q)[:2]),('notification',span(p)!=span(q))]:
            diff[name]+=int(different)
            diff[name+'_clean']+=int(not dirty(p)and not dirty(q)and different)
        diff['clean']+=int(not dirty(p)and not dirty(q))
        diff['unsafe']+=int(not bad(p)and bad(q))
        diff['missed_double']+=int(pa=='1'and qb=='2')
        health=''.join('N'if bad(t)else'Y'for t in (a,b,r))
        controls[health]+=1
        if health=='YYN':
            k=outcome(r);flips[k]+=1
            if k not in first or abs(j)<abs(first[k]['j']):
                first[k]=dict(row=n,j=j,width=a._asdict(),data=b._asdict(),joint=r._asdict())
        # Either direction is distinct as a proposition, not as a proof of cause.
        if pair in ('12','21','1?','?1','22') and x==0 and y==1 and 0<=j<=750:
            erroneous.setdefault(pair,[]).append(j)
    runmap={k:intervals(v) for k,v in words.items()}
    for k in ALL:
        rebuilt=[v for x0,x1,v in runmap[k]for _ in range(x0,x1+1)]
        need(rebuilt==[outcome(t)for t in group[k][2::4]])
    return dict(scan=summary,transitions=transitions,examples={k:v[1]for k,v in pick.items()},
            compare=diff,controls=controls,unexpected=flips,witnesses=first,bands=runmap,
            positive={k:intervals((j,k)for j in t)for k,t in erroneous.items()})
def run(write=False):
    col=json.loads(M.FILE.read_bytes())
    data={i:dict(name=col[str(i)]['name'],records=EXPECTED*len(C),by_corner={})for i in M.COMMON}
    for c,z in getseries():
        for k,i in data.items():
            i['by_corner'][c]=one(c,k,z)
            need(i['by_corner'][c]['scan']['fifo']['fail']==col[str(k)][c]['fifo_failed'])
    for k,d in data.items():
        for label in ('transitions','compare','controls','unexpected'):
            v=Counter()
            for c in C:v.update(d['by_corner'][c][label])
            d[label]=dict(v)
        d['bad']={name:sum(d['by_corner'][c]['scan'][name]['fail']for c in C)for name in ALL}
        need(sum(d['transitions'].values())==d['records']==sum(d['controls'].values()))
    raw=R.pack(data)
    if write:FILE.write_bytes(raw)
    need(FILE.read_bytes()==raw)
    return data

if __name__=='__main__':
    for k,d in run('--write'in sys.argv).items():
        print(k,d['name'],'fail',*(d['bad'][j]for j in ALL),'pin+loop',d['transitions'],'YYN',d['unexpected'])
        print('   mismatch',d['compare'])
