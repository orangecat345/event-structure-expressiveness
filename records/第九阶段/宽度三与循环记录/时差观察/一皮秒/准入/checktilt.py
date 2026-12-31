"""Replay every line of the new closed predictions, including disagreements."""
import json,lzma,sys
from collections import Counter,defaultdict
import tilt as F,trial10 as T
from tilt import need,R
import checksweep as S
import compare as V
import frontier
def check(write=False):
    T.frozen()
    prior=S.prior()|set(frontier.vectors())
    common=Counter(F.group(i)for i,r in enumerate(F.plans()) if r in prior)
    rows=defaultdict(Counter);hist=Counter();witness={}
    errors=[];targets=Counter();failures=Counter()
    for c,n,y,w,p in T.cases():
        r=(p.w0,p.w1,p.s,p.x,p.y,p.changed)
        inside=F.inside(r)
        label=V.outcome(p)
        pulses=S.edges(p)
        wave=w==pulses and p.rises==p.falls==len(pulses)
        matches=wave and y==label
        group=F.group(n)
        for tag in ['all',group,str(c),str(c)+' '+group,'admitted'if inside else 'outside']:
            a=rows[tag]
            a['total']+=1;a['pass']+=int(label=='1');a['warnings']+=p.warnings
            a['unknown']+=bool(p.unknown);a['wave']+=wave;a['label']+=int(y==label);a['match']+=matches
            a['class '+label]+=1
        hist[label]+=1
        z={}
        if inside:z['admitted']=label=='1'
        if group=='ties'and c==0 and r[0:2]==(131,130)and r[2]in (0,1):
            z['tie']= (label=='1')==(r[2]==0)
        if group=='split'and c==3:z['split']=label!='1'and p.rises==p.falls==2
        if group=='setup'and c==2 and p.x==0:
            z['setup at cap'if inside else'setup over cap']=(label=='1')==inside
        for k,v in z.items():
            targets[k]+=1
            if not v:failures[k]+=1
        if not matches or not all(z.values()):
            errors.append(dict(corner=c,expected=[y,w],actual=S.project(p),goals=z))
        if r in ((131,130,0,0,0,-1),(131,130,1,0,0,-1),(132,130,1,0,0,-1),
                 (131,130,2,0,0,-1),(130,130,0,0,0,-1),(76,131,0,0,0,-1),
                 (132,76,172,0,0,79),(76,131,-172,0,0,80),(124,173,160,0,0,79),
                 (124,173,160,0,0,80),(124,173,-160,0,0,80),(124,173,-160,0,0,81)):
            witness.setdefault(str(r),{})[c]=S.project(p)
    need(sum(hist.values())==49152)
    log=dict(classes=hist,score=rows,tests=targets,violations=failures,errors=errors,
             witness=witness,overlap=dict(earlier=len(prior),groups=common,overlap=sum(common.values())))
    b=R.pack(log)
    if write and not T.REPORT.exists():T.REPORT.write_bytes(b)
    need(T.REPORT.read_bytes()==b)
    return log
if __name__=='__main__':
    z=check('--write'in sys.argv)
    for k in ['classes','tests','violations','overlap']:print(k,z[k])
    for k in ['all','outside','admitted',*F.JOBS]:print(k,dict(z['score'][k]))
    print('errors',len(z['errors']),z['errors'][:1])
