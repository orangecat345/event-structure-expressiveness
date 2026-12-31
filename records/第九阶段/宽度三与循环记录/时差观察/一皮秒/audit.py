"""Cross-check new 1 ps observations against the old grids, and check the
exact extent of observation maps. Only pulse-level records, no delay models.
"""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product,groupby
from bisect import bisect_right
from fractions import Fraction as F
import json,sys
import readout as A
from readout import E,R,P,T,need
from meter import train,gaps
C=R.CORNERS
FILE=E/'cross.json'
def overview(rows):
    return dict(sorted(Counter(T.record(p).answer for p in rows).items()))
def input_key(r):
    if isinstance(r,P.Pin):
        return r.corner,r.mode,r.x,r.y,r.skew,r.width,r.width1,r.offset
    return r.corner,r.design,r.mode,r.x,r.y,r.drive
def output_key(r):
    # Ignore absolute time in the log, use all projected interface quantities.
    return tuple(x for n,x in zip(r._fields,r)if n!='row')
def match(kind,rows):
    base=P.load()if kind=='pin'else R.load()
    ref={}
    for p in base:
        k=input_key(p)
        need(ref.setdefault(k,output_key(p))==output_key(p))
    totals=Counter()
    for (j,c,d),series in rows.items():
        for r in series:
            k=input_key(r)
            if k not in ref:continue
            need(ref[k]==output_key(r),'changed observation',j,c,d,r,ref[k])
            totals[j+'_'+d]+=1
    return dict(totals)
def changes(points):
    v={}
    for a,label in points:need(v.setdefault(a,label)==label,'incompatible',a,label,v[a])
    steps=[]
    for x,y in sorted(v.items()):
        if not steps or steps[-1][1]!=y:steps.append([x,y])
    return steps
def weighted(series):
    return dict(sorted(Counter(t.answer for t in series).items()))
def transitions(rows):
    out={}
    for c in C:
        d=out[c]={}
        for j in ('late1','gap1','pulse1','skew1'):
            if (j,c,'raw')not in rows:continue
            raw=rows[j,c,'raw']
            series=list(map(T.record,raw))
            if j=='late1':
                d['notify']=sorted(set(r.lag for r in raw))
                d[j]={str(x)+str(y):changes((r.late,r.answer)for r in series if r.x==x and r.y==y)
                          for x,y in product(range(2),repeat=2)}
            if j=='pulse1':
                d[j]={str(sign):changes((r.pulse,r.answer)for r in series if r.context[1]==sign)
                        for sign in (-1,0,1)}
            if j in ('gap1','skew1'):
                d[j]={str(sign):changes((r.gap,r.answer)for r in series if r.context[1]==sign)
                        for sign in (-1,1)}
            d[j+'_totals']=weighted(series)
    return out
def evaluate(kind,rows):
    out=dict(overlap=match(kind,rows),steps=transitions(rows))
    for d in (['raw']if kind=='pin'else R.NAMES.values()):
        for name in sorted({j for j,c,t in rows}):
            z=[r for c in C for r in rows[name,c,d]]
            if d=='raw':
                out[name]=overview(z)
            else:out[name+'_'+d]=dict(Counter(R.cls(r)for r in z))
    return out
def calibration(rows):
    z=[T.record(p)for(j,c,d),seq in rows.items()if j in('skew1','gap1')and d=='raw'for p in seq]
    old=json.loads(T.FILE.read_bytes())
    guessed={c:tuple(map(F,old['active'][c]))for c in C}
    res={}
    for name,guess in [('simple',lambda x:T.rate(x.gap,T.REF[x.corner])),
        ('precise',lambda x:T.rate(x.gap,T.REF[x.corner],T.PRECISION)),
        ('absolute',lambda x:old['labels'][x.corner][bisect_right(guessed[x.corner],x.gap)])]:
        res[name]={}
        for code in ('pin','fifo'):
            group=[r for r in z if r.bench==code]
            if not group:continue
            missed=[r for r in group if guess(r)!=r.answer]
            res[name][code]=dict(n=len(group),errors=len(missed),
                 by_corner=dict(Counter(r.corner for r in missed)),
                 first=[(T.tag(r),guess(r))for r in missed[:2]])
    return res
def test(write=False):
    source={}
    d={}
    for kind in ('pin','fifo'):
        _,rows=A.stored(kind)
        d[kind]=evaluate(kind,rows)
        source.update(rows)
    d['transfer']=calibration(source)
    d['pin_to_fifo']=prelock(source)
    if write:FILE.write_bytes(R.pack(d))
    need(FILE.read_bytes()==R.pack(d))
    return d
def main():
    for kind in ('pin','fifo'):
        if kind not in sys.argv:continue
        _,rows=A.stored(kind)
        d=evaluate(kind,rows)
        print(kind,{k:v for k,v in d.items()if k!='steps'})
        for c,x in d['steps'].items():
            print(c,{k:v for k,v in x.items()if 'totals'not in k})
        print(calibration(rows))
    if 'all'in sys.argv:print(test('--write'in sys.argv)['transfer'])

def prelock(rows):
    import predict
    need(predict.codes()==predict.FILE.read_bytes())
    need(R.digest(predict.FILE.read_bytes())=='f4d4c48a0bdc602d5c089358023e14b30ab43e3573b1a3e3bf95b570dbe52b70')
    fx=json.loads(predict.FILE.read_bytes())
    out={}
    for c in C:
        diff=[];z=Counter()
        for p in rows['skew1',c,'raw']:
            a=fx[c][750+p.skew];b=R.cls(p)
            z[a+b]+=1
            if a!=b:diff.append((p.row,p.skew,max(0,abs(p.skew)-T.REF[c]),a,b))
        out[c]=dict(count=sum(z.values()),wrong=len(diff),pairs=dict(z),
                 wrong_pass=sum(i=='1'for _,_,_,i,j in diff),
                 wrong_binary=sum((i=='1')!=(j=='1')for _,_,_,i,j in diff),
                 examples=diff[:8])
    return out
if __name__=='__main__':main()
