"""Blind marker-path test. Re-extract just the 17 probe traces for the raw
column in every 16th sample with --archive. No PDK needed for normal replay.
"""
from bisect import bisect_left
from collections import Counter,defaultdict
import json,sys,lzma
import entry as F,trial11 as T
from entry import need,R,E,stages,gates
import checksweep as S
import tilt as D,frontier,scope
import compare as V
WAVES=E/'probes.jsonl.xz'
def probes(write=False):
    B=bytearray()
    plans=F.plans()
    for c,name in enumerate(R.CORNERS):
        folder=T.FOLDER/name
        signals=scope.parse_wave(folder/'wave.vcd','front')
        f=folder/'focus1.log'
        seen=0
        for p,v in scope.records(f,scope.P.Full,768):
            if p.id:continue
            n=(p.n-1)*16;r=plans[n]
            T.L.validate('focus1',p,r)
            need(n==seen*16 and p.last==p.start)
            seen+=1
            end=p.last+max(p.w0,p.w1)+37000
            keep={}
            for k,w in signals.items():
                start=bisect_left(w,(p.start,''))
                stop=bisect_left(w,(end,''))
                need(start>=1)
                if k not in ('x','y','bitI','bitJ','capture','phase'):need(w[start-1][1]=='0',k,n,c)
                keep[k]=[[t-p.last,z]for t,z in w[start:stop]]
            B.extend((json.dumps([c,n,keep],separators=(',',':'))+'\n').encode())
        need(seen==768)
    if write and not WAVES.exists():WAVES.write_bytes(lzma.compress(B))
    need(lzma.decompress(WAVES.read_bytes())==B)
    return R.digest(B)

def audit_probes(ref):
    b=lzma.decompress(WAVES.read_bytes())
    errors=[]
    count=Counter();first=defaultdict(set);positive=defaultdict(set)
    steps=stages()['front'];clk=gates()['front']
    rows=F.plans()
    for i,line in enumerate(b.splitlines()):
        c,n,t=json.loads(line)
        need(i==c*768+n//16 and n%16==0)
        p,q=steps[c],clk[c]
        count['rows']+=1
        need(t['Z']==t['out']==t['notify']==ref[c,n])
        # Before acknowledgement is requested. A later return event may
        # legitimately change the flags a second time.
        cut=t['ret'][0][0] if t['ret']else 10000
        need(cut>0)
        for e,z in enumerate('IJ'):
            w=rows[n][e];m=p['wires'][e]
            need(t['in'+z]==t['d'+str(e)]==[[0,'1'],[w,'0']])
            need(t['path'+z]==t['A'+str(e+1)]and t['flag'+z]==t['BC'[e]])
            trigger=[[q['up'],'1'],[w+q['down'],'0']]if w>=q['up']else[]
            flag=[[m['marker'],'1']] if F.write_ok(q,w)else[]
            path=[[m['up'],'1'],[w+m['down'],'0']]if w>=m['minimum']else[]
            for name,r in [('trig',trigger),('flag',flag),('path',path)]:
                v=[a for a in t[name+z]if a[0]<cut]
                need(not r or r[-1][0]<cut)
                count[name]+=int(r==v)
                if v!=r:errors.append([c,n+1,z,w,name,r,v])
                if w<=96:
                    tag=str(c)+z+name
                    first[tag].add(w)
                    if v:positive[tag].add(w)
    need(count['rows']==3072)
    intervals={}
    for tag,s in first.items():
        need(s==set(range(1,97)))
        a=positive[tag];m=min(a,default=None)
        intervals[tag]=dict(minimum=m,total=len(a),gaps=sorted(set(range(m,97))-a)if m else [])
    return dict(checksum=R.digest(b),totals=count,errors=errors,intervals=intervals)

def check(write=False):
    T.frozen();prior=S.prior()|set(frontier.vectors())|set(D.plans())
    plans=F.plans()
    steps=stages()['front'];gc=gates()['front']
    count=Counter();by=defaultdict(Counter);cards={};errors=[];ref={}
    for c,n,y,w,p in T.cases():
        r=plans[n]
        need((p.w0,p.w1,p.s,p.x,p.y,p.changed)==r)
        label=V.outcome(p)
        trace=S.edges(p)
        legacy=F.D.evaluate(steps[c],p.s,p.w0,p.w1,p.x,p.changed)
        ok_wave=(trace==w and p.rises==p.falls==len(w))
        ok=(y==label and ok_wave)
        prev=(label==legacy.label and trace==legacy.wave and p.rises==p.falls==len(legacy.wave))
        a=F.admitted(r)
        gate=all(F.write_ok(gc[c],u)for u in r[:2])
        count[label]+=1
        for k in ['all',str(c),'captured'if gate else'blank','admitted'if a else'outside',
                 'new_bound'if a and min(r[:2])<76 else'other']:
            z=by[k];z['rows']+=1;z['pass']+=int(label=='1');z['category']+=int(label==y)
            z['wave']+=int(ok_wave);z['hit']+=int(ok);z['previous_hit']+=int(prev)
            z['violations']+=p.warnings;z['unknown']+=bool(p.unknown)
            z['case '+label]+=1
        if not ok or(a and label!='1'):
            errors.append(dict(corner=c,forecast=[y,w],read=S.project(p),admit=a))
        if not n%16:
            ref[c,n]=[[k,t]for l,h in trace for k,t in [(l,'1'),(h,'0')]]
        if r in [(46,131,0,0,0,-1),(47,131,0,0,0,-1),(132,46,0,0,0,-1),(132,47,0,0,0,-1),
                 (131,75,0,0,0,-1),(131,76,0,0,0,-1),(47,131,87,1,1,-1)]:
            cards.setdefault(str(r),{})[c]=dict(observed=S.project(p),old=[legacy.label,legacy.wave])
    need(sum(count.values())==49152 and len(ref)==3072)
    z=dict(classes=count,scores=by,cards=cards,errors=errors,earlier=len(prior),repeat=len(set(plans)&prior),
           probes=audit_probes(ref))
    raw=R.pack(z)
    if write and not T.REPORT.exists():T.REPORT.write_bytes(raw)
    need(T.REPORT.read_bytes()==raw)
    return z
if __name__=='__main__':
    write='--write'in sys.argv
    if write or '--archive'in sys.argv:print('probes',probes(write))
    s=check(write)
    print(s['classes'],s['repeat'],len(s['errors']),s['errors'][:1])
    print(s['probes']['totals'],len(s['probes']['errors']),s['probes']['errors'][:2])
    for k in ['all','admitted','new_bound','blank']:print(k,dict(s['scores'][k]))
