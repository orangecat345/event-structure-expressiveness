"""Compare predicted and observed labels and notification times for trial 09.
Also check the exact all-bit-pairs radius on the closed-loop sample. No
external files, simulator or network needed after parsing.
"""
from collections import Counter,defaultdict
import json,sys,lzma
import frontier as F
from frontier import E,BASE,R,B,need,passbox,stages
import trial9 as T
import readout as A,compare as V,fitcheck as M
import window as W
def edges(r):return M.intervals(r.lag,r.high,r.lag2,r.high2)
def prior():
    fixed=set(B.planned())
    return fixed | {(x.p0,x.p1,x.s,x.x,x.y,x.change) for x in M.tests() if x.side=='front'}
def project(p):
    return dict(n=p.row,s=p.s,widths=[p.w0,p.w1],bits=[p.x,p.y],change=p.changed,
                  label=V.outcome(p),intervals=edges(p),sample=p.sample,toggles=p.toggle,unknown=p.unknown,
                  warnings=p.warnings,bad=p.bad)
def coincidence():
    vectors=F.vectors()
    old=prior()
    overlap=Counter(F.name(i)for i,t in enumerate(vectors)if t in old)
    return dict(previous=len(old),in_previous=overlap,vectors=len(vectors))
def check(write=False):
    T.frozen()
    counts=Counter();scores=defaultdict(Counter)
    matrix=defaultdict(Counter);summary=defaultdict(Counter)
    errors=[];cards={};seen=set()
    for c,n,y,w,p in T.cases():
        need((c,n)not in seen)
        seen.add((c,n))
        typ=F.name(n);label=V.outcome(p)
        in_box=passbox((p.w0,p.w1,p.s,p.x,p.y,p.changed))
        z=edges(p)
        equal=(w==z and p.rises==p.falls==len(z))
        for tag in ('all',str(c),typ,str(c)+' '+typ,'inside_rect'if in_box else'outside_rect'):
            a=scores[tag];a['rows']+=1
            a['intervals']+=int(equal);a['labels']+=int(y==label);a['both']+=int(equal and y==label)
            a['violations']+=p.warnings;a['unknown']+=bool(p.unknown);a['pass']+=int(label=='1')
            matrix[tag][y+label]+=1
        counts[label]+=1
        if not equal or y!=label:
            errors.append(dict(corner=c,index=n+1,expected=[y,w],got=project(p)))
        key=(p.w0,p.w1,p.s,p.x,p.y,p.changed)
        if key in [(130,130,0,0,0,-1),(131,131,0,0,0,-1),(131,131,171,0,0,79),
                   (131,131,171,0,0,-1),(131,131,172,0,0,-1),
                   (131,131,160,0,0,79),(131,131,160,0,0,80),(131,131,0,0,0,239),(131,131,0,0,0,240)]:
            cards.setdefault(str(key),{})[c]=project(p)
        if c=={'short':0,'late':2,'gap':3}.get(typ):summary[typ][label]+=1
    need(len(seen)==49152)
    z=dict(counts=counts,scores=scores,matrix=matrix,targets=summary,errors=errors,witnesses=cards,overlap=coincidence())
    b=R.pack(z)
    if write and not T.REPORT.exists():T.REPORT.write_bytes(b)
    need(T.REPORT.read_bytes()==b)
    return z
def loop(write=False):
    # All four input words, including 10 and 11. Require both observed
    # notification pulses and actual downstream events where determinate.
    _,allrows=A.stored('fifo');hist=Counter();by={};seen=set();n=0
    for c,k in enumerate(R.CORNERS):
        rows=allrows['skew1',k,'raw']
        by[c]=dict()
        h=stages()['back'][c]
        for r in rows:
            j=r.skew;e=int(j<0)
            key=(c,j,r.x,r.y)
            need(key not in seen and j==r.drive and r.width==r.width1==[292,233,122,121][c])
            seen.add(key)
            want=F.D.evaluate(h,j,r.width,r.width1,r.x,-1)
            label=R.cls(r)
            need(label==want.label and M.intervals(r.lag,r.duration,r.lag2,r.duration2)==want.wave)
            hist[label]+=1
            if label!='?':need(r.takes==r.outputs==r.returns==int(label))
            if -156<=j<=155:
                need(label=='1'and not r.violation)
                n+=1
        for e in (0,1):
            items=[r for r in rows if (r.skew<0)==bool(e) and R.cls(r)!='1']
            first=min(abs(r.skew)for r in items)
            edge=[r for r in items if abs(r.skew)==first]
            need(len(edge)==4 and {R.cls(r)for r in edge}=={'?'})
            w=rows[0].width
            need(first==W.sample(h,e,w)[0])
            by[c]['IJ'[e]]=dict(width=w,first_bad=first,rows=[r.row for r in edge])
    need(len(seen)==4*1501*4 and n==312*16)
    out=dict(status=hist,first=by,asymmetric_ok=n,all=len(seen),symmetric_ok=311*16)
    b=R.pack(out);p=E/'loop.json'
    if write and not p.exists():p.write_bytes(b)
    need(p.read_bytes()==b)
    return out
if __name__=='__main__':
    w='--write'in sys.argv
    print(loop(w))
    if '--loop'in sys.argv:raise SystemExit
    d=check(w)
    print(d['counts'],d['targets'],d['overlap'])
    for k in ['all','inside_rect','outside_rect',*F.JOBS]:print(k,dict(d['scores'][k]))
    print(len(d['errors']),d['errors'][:2])
