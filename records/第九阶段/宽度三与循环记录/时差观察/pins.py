"""Accumulate R04 pin diagnostics for the *same raw source* as R06.
We store structured interface observations, not PDK files or full simulator logs.
"""
from readings import ROOT,CORNERS,EVIDENCE,need,digest,pack
from pathlib import Path
import json,os,re,sys,lzma
from collections import Counter,namedtuple
PINS=Path(os.getenv('WM2_PINS',ROOT.parent/'r04'))
TAG='id n mode sg w0 w1 x y start last rs fs lag width lag2 width2 tog samp par nf0 nf1 unknown protocol bad off'
Full=namedtuple('Full',TAG)
Pin=namedtuple('Pin','corner row mode skew width width1 x y rises falls lag duration lag2 duration2 toggles sample unknown protocol bad offset warnings')
FILE=EVIDENCE/'pin.jsonl.xz'
META=EVIDENCE/'pins.json'
def convert(c,r,v):
    need(r.w0>0 and r.w1>0 and r.x in (0,1)and r.y in(0,1))
    need(r.rs==r.fs and 0<=r.rs<=2)
    if r.mode<=3:
        need(r.off==(200000 if r.mode==3 and abs(r.sg)==100000 else 0) and not r.protocol and r.rs in (1,2))
        need(r.w0 in (500,1000,2000)and r.w1 in (500,1000,2000))
        need(r.unknown==0 if not v else r.unknown>0)
        need(r.bad==(r.rs==2))
        if not r.unknown:need(r.tog==r.rs)
    return Pin(c,r.n,r.mode,r.sg,r.w0,r.w1,r.x,r.y,r.rs,r.fs,r.lag,r.width,r.lag2,r.width2,r.tog,r.samp,
               r.unknown,r.protocol,r.bad,r.off,v)
def capture():
    info={}
    cols=[]
    def key(file,name):
        b=file.read_bytes()
        info[name]=digest(b)
        return b
    a=json.loads(key(PINS/'map.json','r04/map.json'))
    b=json.loads(key(ROOT/'map.json','r06/map.json'))
    need(a['0']==b['0']and a['0']['name']=='raw')
    top=a['0']['file']
    src=ROOT.parent.parent/'src'
    need(digest(key(src/top,'src/'+top))==a['0']['sha256'])
    I=json.loads(key(PINS/'inputs.json','r04/inputs.json'))
    J=json.loads(key(ROOT/'inputs.json','r06/inputs.json'))
    for v,n in [(I,'isolated.sv'),(J,'loop.sv')]:
        need(v['driver.sv']==digest(key(src.parent/'eda'/n,'eda/'+n)),'driver',n)
    for f in ('delay1U.v','delay2U.v','delay6U.v','contTap.v'):
        need(I[f]==J[f]==digest(key(src/f,'src/'+f)),f)
    manifest=key(PINS/'guest.sha256','r04/guest.sha256')
    hashes={f:h for h,f in (s.split('  ',1)for s in manifest.decode().splitlines())}
    rows=[]
    for c in CORNERS:
        file=c+'/scan.log'
        data=key(PINS/file,'r04/'+file)
        need(hashes[file]==digest(data))
        text=data.decode('utf8',errors='replace')
        need('BENCH_DONE'in text and 'Doing SDF annotation ...... Done'in text and 'Fatal:'not in text)
        tally=Counter();bad=Counter();warn=Counter();totals={}
        for line in text.splitlines():
            if 'Timing violation in' in line:
                m=re.search(r'in bench\.dut\.[A-Za-z0-9]+_(\d+)(?:\.|\s|$)',line)
                need(m is not None)
                warn[int(m[1])]+=1
            elif line.startswith('TX,'):
                r=Full(*map(int,line.split(',')[1:]))
                tally[r.id]+=1
                bad[r.id]+=r.bad
                need(tally[r.id]==r.n)
                if r.id==0:rows.append(convert(c,r,warn[r.id]))
                warn[r.id]=0
            elif line.startswith('TOTAL,'):
                i,n,k=map(int,line.split(',')[1:])
                need(i not in totals)
                totals[i]=n,k
        need(set(totals)==set(range(len(a)))and all(v==(tally[i],bad[i])for i,v in totals.items()))
        need(not any(warn.values()))
    decoded=''.join(json.dumps(r,separators=(',',':'))+'\n'for r in rows).encode('utf8')
    return lzma.compress(decoded),pack(dict(inputs=info,columns=Pin._fields,records=len(rows),decoded_sha256=digest(decoded)))
def load():
    info=json.loads(META.read_bytes())
    data=lzma.decompress(FILE.read_bytes())
    need(info['decoded_sha256']==digest(data)and info['columns']==list(Pin._fields))
    rows=[Pin(*json.loads(t))for t in data.splitlines()]
    need(info['records']==len(rows)==4*6538)
    for c in CORNERS:
        t=[r for r in rows if r.corner==c]
        need([r.row for r in t]==list(range(1,6539)))
        need(Counter(r.mode for r in t)=={1:4812,2:369,3:605,5:270,6:482})
        for r in t:
            if r.mode<=3:
                need(r.width in (500,1000,2000)and r.width1 in (500,1000,2000))
                need(r.offset==(200000 if r.mode==3 and abs(r.skew)==100000 else 0) and not r.protocol and r.rises==r.falls and r.rises in (1,2))
                need(bool(r.unknown)==bool(r.warnings))
                need(r.bad==(r.rises==2))
                if not r.unknown:need(r.toggles==r.rises)
    return rows
def run(archive=False,write=False):
    if archive:
        buf,src=capture()
        if write:
            FILE.write_bytes(buf)
            META.write_bytes(src)
        need(lzma.decompress(buf)==lzma.decompress(FILE.read_bytes())and src==META.read_bytes())
    rows=load()
    return {m:len([x for x in rows if x.mode==m])for m in (1,2,3,5,6)}
if __name__=='__main__':print(run('--archive'in sys.argv,'--write'in sys.argv))
