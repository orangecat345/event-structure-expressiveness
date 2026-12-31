"""Separate, direct rectangular sums over the archived binary records.
No reuse of the optimization, rank order, prefix summation, or status routines.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import json,lzma,struct,hashlib
ROOT=Path(__file__).resolve().parent/'evidence'
def read(f):return json.loads((ROOT/f).read_bytes())
def must(t,*args):
    if not t:raise ValueError(args)
def verify():
    spec=read('grid.json');meta=read('matrix.json');quotes=read('quotes.json')
    loop=read('crossbench.json');timing=read('limits.json')
    common={0,1,2,3,6,12,13,16}
    corners=['ssg_v0p81_-40c','ssg_v0p81_125c','ffg_v0p99_-40c','ffg_v0p99_125c']
    ws=spec['width'];ds=spec['change_after_last_request'];ss=spec['skew']
    must(ws==quotes['width']and ds==quotes['change']and ss==quotes['skew'])
    must(spec['bit_pairs']==['00','10','01','11']and sorted(set(ds))==ds and ds[:2]==[-1,0])
    must(sorted(set(ws))==ws and sorted(set(ss))==ss and [len(x)for x in (ws,ds,ss)]==[10,25,27])
    content=lzma.decompress((ROOT/'matrix.xz').read_bytes())
    must(hashlib.sha256(content).hexdigest()==meta['decoded_sha256'])
    span=struct.calcsize('<4i4B2HBH')
    must(span==27 and len(content)==3240000*span)
    row=dict()
    for n,(w,d,s,xy) in enumerate(product(ws,ds,ss,spec['bit_pairs'])):
        row[w,d,s,xy]=n
    def field(c,i,r):
        n=row[r['width'],r['change'],r['skew'],str(r['x'])+str(r['y'])]
        return struct.unpack_from('<4i4B2HBH',content,((c*27000+n)*30+i)*span)
    bad=Counter();tally=Counter();total=Counter()
    for n,values in enumerate(struct.iter_unpack('<4i4B2HBH',content)):
        u,i=divmod(n,30)
        c,j=divmod(u,27000)
        w,d=divmod(j//108,25)
        if values[-2] or values[-1]:
            bad[i,w,d]+=1
            tally[i,c,j//13500]+=1
            total[i]+=1
        else:
            must(values[4:10]==(1,1,1,1,0,0)and values[0]>=0 and values[1]>0)
    allow={};fee={};certified=0;picks=0
    for i in range(30):
        ix=str(i)
        a=meta['variants'][ix];z=quotes['columns'][ix]
        must(all(z[k]==val for k,val in a.items()))
        fee[i]=int(float(a['area'])*1000+.5)
        must(fee[i]>=7000 and len(a['sha256'])==64)
        must(z['fails']==total[i]and z['totals'].get('1',0)==108000-total[i])
        ok=True
        for c,k in enumerate(corners):
            log=meta['logs'][k]
            if log['nominal']['totals'][i]!=[16,0]or log['nominal']['warnings'].get(ix,0):ok=False
            for j,job in enumerate(['gridA','gridB']):
                must(tally[i,c,j]==log[job][i]['bad_or_warning'])
        must(z['nominal']==ok)
        both=False;strict=False
        if i in common:
            prev=a['old_checks'];t=loop[ix]
            must(a['name']==timing[ix]['name']==t['name']and a['sha256']==timing[ix]['sha256'])
            both=not any([prev['stream'],prev['stream_violations'],prev['terminal'],t['bad']['fifo']])
            strict=both and t['bad']['match1']==0
            if both:must(z['fifo_fire']==max(timing[ix][k]['max_take']for k in corners))
        must(z['joint_class']==both)
        for u,p in enumerate(ws):
            names=z['rows'][u]
            must(names['pulse']==p)
            ceiling=None
            for v,d in enumerate(ds):
                fail=sum(bad[i,k,l]for k in range(u,10)for l in range(v+1))
                must(fail==names['bad'][v],i,p,d)
                if not fail:ceiling=d
                for key,sel in [('pins',True),('both',both),('plus_replay',strict)]:
                    allow[key,i,p,d]=bool(ok and sel and fail==0)
            must(ceiling==names['max_change'])
            witness=names['first_failure']
            if ceiling==ds[-1]:must(witness is None)
            else:
                r=witness['drive'];c=witness['corner']
                vals=field(c,i,r)
                must(dict(zip(meta['grid']['fields'],vals))==witness['sample'])
                must((vals[-1]or vals[-2])and r['width']>=p and r['change']==ds[0 if ceiling is None else ds.index(ceiling)+1])
                certified+=1
        for k,case in z['examples'].items():
            labels=[]
            for key in ('stable','wide','joint'):
                e=case[key];x=field(e['corner'],i,e['drive'])
                must(dict(zip(meta['grid']['fields'],x))==e['sample'])
                labels.append(bool(x[-1]or x[-2]))
            must(labels==([False,True,False]if k.startswith('wide_failure_')else[False,False,True]))
            picks+=1
    counts=Counter();minima=Counter();prices=0
    for key,t in quotes['prices'].items():
        for u,w in enumerate(ws):
            for v,d in enumerate(ds):
                live={i for i in range(30)if allow[key,i,w,d]}
                top={i for i in live if all(fee[i]<=fee[j] for j in live)}
                entry=t[u][v]
                must(set(entry['valid'])==live and set(entry['min_area'])==top)
                prices+=1
                counts[key]+=int(bool(live))
                for i in top:minima[key+' '+str(i)]+=1
    must(prices==750 and sum(counts.values())==449)
    return dict(raw=len(content)//span,contracts=prices,nonempty=dict(counts),fail_cert=certified,extra=picks,
                first_choices=dict(minima))
if __name__=='__main__':print(verify())
