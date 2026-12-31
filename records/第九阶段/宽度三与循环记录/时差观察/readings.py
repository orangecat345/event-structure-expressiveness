"""Rebuild observation evidence from archived R06. Does not run any EDA tool."""
from collections import Counter,defaultdict,namedtuple
from pathlib import Path
import os,json,hashlib,sys,lzma,re
from itertools import product
from fractions import Fraction
from meter import gaps,choose,train,need
HERE=Path(__file__).resolve().parent
ROOT=Path(os.getenv('WM2_ARCHIVE',HERE.parent.parent/'两路WaitMerge闭环'/'runs'/'r06'))
CORNERS=['ssg_v0p81_-40c','ssg_v0p81_125c','ffg_v0p99_-40c','ffg_v0p99_125c']
NAMES={0:'raw',3:'set0d0',8:'aset0d0'}
Fields='id n mode sg x y start t0 t1 w0 w1 rs fs lag width lag2 width2 ntake nout nreturn nf0 nf1 tog samp par unknown protocol up lower bad sample_t offer_t ret_t check_t r0 r1 b0 b1'
Record=namedtuple('Record',Fields)
View=namedtuple('View','corner design row mode drive skew x y width width1 lag duration lag2 duration2 rises takes outputs returns unknown violation bad')
EVIDENCE=HERE/'evidence'
SCAN=EVIDENCE/'transactions.jsonl.xz'
INFO=EVIDENCE/'origin.json'
CHECK=EVIDENCE/'classification.json'
def digest(b):
    return hashlib.sha256(b).hexdigest()
def pack(data):
    return (json.dumps(data,ensure_ascii=False,indent=1,sort_keys=True)+'\n').encode('utf8')

def windows(src,bit,t0,end):
    """Top-level public pins, little bit index in the declared descending bus."""
    need(re.search(r'\$timescale\s+1ps\s+\$end',src))
    names={'req0','req1','notify','take','outgoing','returned','ack'}
    symbols={}
    intervals={n:[]for n in names}
    last={}
    for line in src.splitlines():
        if line.startswith('$var '):
            _,kind,width,sym,net,order,_=line.split()
            if net in names:
                need(width=='23'and order=='[22:0]')
                symbols[sym]=net
        elif line.startswith('#'):
            time=int(line[1:])
            if time>=end:break
        elif line[:1] in ('b','B'):
            digits,sym=line[1:].split()
            if sym not in symbols:continue
            t=symbols[sym]
            bit0=digits[-1-bit]if len(digits)>bit else digits[0]if digits[0]in'xXzZ'else'0'
            prev=last.get(t,None)
            last[t]=bit0
            if time<t0:continue
            need(prev in ('0','1')and bit0 in '01','unknown in sample',time,t)
            if prev==bit0:continue
            if bit0=='1':
                intervals[t].append([time])
            else:
                need(intervals[t]and len(intervals[t][-1])==1,t,time)
                intervals[t][-1].append(time)
    need(set(symbols.values())==names)
    need(all(len(i)==2 and i[0]<i[1]for l in intervals.values()for i in l))
    return intervals

def scan(text):
    counts=Counter();bad=Counter();warn=Counter()
    totals={}
    lines=[]
    for line in text.splitlines():
        if 'Timing violation in' in line:
            a=re.search(r'in bench\.dut\.[a-zA-Z0-9]+_(\d+)(?:\.|\s|$)',line)
            need(a is not None)
            warn[int(a[1])]+=1
        elif line.startswith('LOOP,'):
            r=Record(*map(int,line.split(',')[1:]))
            counts[r.id]+=1
            need(counts[r.id]==r.n,'row index',r.id)
            bad[r.id]+=r.bad
            if r.id in NAMES:lines.append((r,warn[r.id]))
            warn[r.id]=0
        elif line.startswith('TOTAL,'):
            i,n,k=map(int,line.split(',')[1:])
            need(i not in totals)
            totals[i]=n,k
    need('BENCH_DONE'in text and 'Doing SDF annotation ...... Done'in text and 'Fatal:'not in text)
    need(set(totals)==set(range(23)) and all(t==(counts[i],bad[i])for i,t in totals.items()))
    need(not any(warn.values()))
    return lines

def capture():
    manifest=(ROOT/'guest.sha256').read_bytes()
    hashes={f:h for h,f in (s.split('  ',1)for s in manifest.decode().splitlines())}
    meta={'inputs':{'guest.sha256':digest(manifest)}}
    names=(ROOT/'map.json').read_bytes()
    meta['inputs']['map.json']=digest(names)
    need(all(json.loads(names)[str(k)]['name']==v for k,v in NAMES.items()))
    def read(c,f):
        name=c+'/'+f
        b=(ROOT/name).read_bytes()
        h=digest(b)
        need(hashes[name]==h,'manifest mismatch',name)
        meta['inputs'][name]=h
        return b.decode('utf8',errors='replace')
    def view(c,r,v):
        shift=int(r.id==3 and c==CORNERS[1])
        need(r.w0+shift==r.w1 and r.t1-r.t0==r.sg-shift and r.r0==r.r1==r.b0==r.b1==1,'malformed input',c,r)
        need(r.rs==r.fs and r.rs in(1,2))
        need(v in (0,1)and bool(r.unknown)==bool(v))
        need(bool(r.protocol)==bool(r.unknown))
        return View(c,NAMES[r.id],r.n,r.mode,r.sg,r.t1-r.t0,r.x,r.y,r.w0,r.w1,r.lag,r.width,r.lag2,r.width2,
                    r.rs,r.ntake,r.nout,r.nreturn,r.unknown,v,r.bad)
    rows=[]
    for c in CORNERS:
        for r,v in scan(read(c,'scan.log')):
            if r.n in (703,723,739)and c==CORNERS[0] and r.id==0:
                meta.setdefault('witness',[]).append({k:r._asdict()[k]for k in 'n t0 t1 w0 w1 check_t lag lag2 ntake nout sample_t offer_t ret_t'.split()})
            rows.append(view(c,r,v))
    examples=scan(read(CORNERS[0],'example.log'))
    wave=read(CORNERS[0],'wave.vcd')
    meta['vcd']={}
    for r,v in examples:
        if r.sg!=500:continue
        q=view(CORNERS[0],r,v)
        zero=max(r.t0,r.t1)
        W=windows(wave,r.id,r.start-1,r.check_t+42000)
        rel={k:[[a-zero,b-zero]for a,b in w]for k,w in W.items()}
        need(rel['req0']==[[-500,-208]]and rel['req1']==[[0,292]])
        need(rel['notify']==[[a,a+d]for a,d in [(q.lag,q.duration),(q.lag2,q.duration2)]if a>=0])
        need(len(rel['take'])==r.ntake and len(rel['outgoing'])==r.nout and len(rel['returned'])==r.nreturn)
        if r.id==0:
            need(rel['notify'][1][1]<rel['returned'][0][0]and rel['take'][1][0]>rel['ack'][0][0])
        meta['vcd'][q.design]=dict(zero=zero,row=r.n,signals=rel)
    need(len(meta['vcd'])==3)
    meta['columns']=list(View._fields)
    compressed=lzma.compress(''.join(json.dumps(row,separators=(',',':'))+'\n'for row in rows).encode())
    meta['raw_rows']=len(rows)
    meta['decoded_sha256']=digest(lzma.decompress(compressed))
    return compressed,pack(meta)

def load():
    meta=json.loads(INFO.read_bytes())
    b=lzma.decompress(SCAN.read_bytes())
    need(digest(b)==meta['decoded_sha256']and meta['columns']==list(View._fields))
    rows=[View(*json.loads(t))for t in b.splitlines()]
    need(len(rows)==meta['raw_rows']==18432)
    return rows

def cls(r):
    if r.unknown or r.violation:
        need(r.unknown and r.violation and r.bad)
        return '?'
    if r.bad:
        need(r.rises==r.takes==r.outputs==r.returns==2,'other failure')
        return '2'
    need(r.rises==r.takes==r.outputs==r.returns==1,'not clean')
    return '1'

def order(r):
    names=['I+','I-','J+','J-']
    times=[0,r.width,r.skew,r.skew+r.width1]
    return ' '.join('='.join(n for n,t in zip(names,times)if t==s)for s in sorted(set(times)))

def classify(rows):
    for design,c in product(NAMES.values(),CORNERS):
        t=[r for r in rows if r.corner==c and r.design==design]
        need(len(t)==1536==len(set(r.row for r in t)))
        need(Counter(r.mode for r in t)=={1:1284,2:201,3:51})
        need(set((r.drive,r.x,r.y)for r in t if r.mode==1)==set(product(range(-4000,4001,25),range(2),range(2))))
        need(set(r.width for r in t)=={[292,233,122,121][CORNERS.index(c)]})
        if design!='raw':need(all(cls(r)=='1'for r in t))
    raw=[r for r in rows if r.design=='raw']
    triples=[r for r in raw if r.row in(703,723,739)and r.corner==CORNERS[0]]
    need(len(triples)==3 and {order(r)for r in triples}=={'I+ I- J+ J-'} and
         {(r.x,r.y,r.width,r.mode)for r in triples}=={(0,1,292,1)} and
         sorted((r.skew,cls(r))for r in triples)==[(375,'1'),(500,'2'),(600,'1')])
    trainset=[r for r in raw if r.mode==1]
    extra=[r for r in raw if r.mode!=1]
    points=[(r.corner,abs(r.skew),cls(r))for r in trainset]
    bank,dual,active,values,guess=train(points)
    mid,d,local,vals,midpoint=train(points,'middle')
    need(bank==[175,225,250,325,400,425,475,525,600]and mid==[x-Fraction(25,2)for x in bank])
    need(values==vals)
    need(all(guess(r.corner,abs(r.skew))==midpoint(r.corner,abs(r.skew))==cls(r)for r in raw))
    need(len(extra)==1008)
    # Context can include full raw edge comparison, data bits and order of arrival.
    also,ds=gaps([((r.corner,order(r),r.x,r.y),abs(r.skew),cls(r))for r in trainset])
    need(choose(ds)[0]==bank and min(y-x for x,y,*_ in ds)==25)
    need(len(choose(ds,24)[0])==9)
    try:choose(ds,25)
    except ValueError:pass
    else:raise AssertionError('ambiguous at boundary')
    # Check each signal class independently of data in the finite sample.
    total={name:{c:dict(Counter(cls(r)for r in rows if r.design==name and r.corner==c))for c in CORNERS}for name in NAMES.values()}
    need(Counter(cls(r)for r in raw)=={'1':5974,'2':104,'?':66})
    need(sum(r.bad for r in raw)==170)
    out=dict(selected=[r._asdict()for r in triples],totals=total,calibration=len(trainset),additional=len(extra),
             tested_earlier=sum(1 for r in extra if abs(r.skew)%25==0 and abs(r.skew)<=4000),
             guards=list(map(int,bank)),midpoints_twice=[int(2*t)for t in mid],independent_gaps=dual,contexts={})
    for c in CORNERS:
        u=active[c]
        out['contexts'][c]=dict(thresholds=list(map(int,u)),answers=values[c],adaptive=len(u).bit_length(),
                             counts=dict(Counter(cls(r)for r in trainset if r.corner==c)))
    return out

def run(write=False,archive=False):
    if archive:
        b,src=capture()
        if write:
            EVIDENCE.mkdir(exist_ok=True)
            SCAN.write_bytes(b);INFO.write_bytes(src)
        need(lzma.decompress(b)==lzma.decompress(SCAN.read_bytes())and src==INFO.read_bytes())
    rows=load()
    data=classify(rows)
    if write:CHECK.write_bytes(pack(data))
    need(CHECK.read_bytes()==pack(data))
    print(len(rows),'transactions',data['guards'])
    for k,u in data['contexts'].items():print(k,u)
    return data
if __name__=='__main__':run('--write'in sys.argv,'--archive'in sys.argv)
