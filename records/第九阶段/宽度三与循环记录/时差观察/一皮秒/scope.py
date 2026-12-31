"""Independent internal replay on raw. It reads traces and compares every
public projection with its earlier measurement, prior to matching stages.
No VCD parser library required; the checksum covers the compact time records.
"""
from collections import defaultdict,Counter,namedtuple
from bisect import bisect_left
from pathlib import Path
import sys,hashlib,lzma,json,re
import joint as J
import readout as A
from readout import need,E,T,R,P
from margins import C,records
from compare import outcome
FOLDERS={'front':A.HERE/'front_r6','back':A.HERE/'back_r7'}
PROBES='inI inJ bitI bitJ ret trigI trigJ flagI flagJ pathI pathJ A1 A2 B C Z out'.split()
TOP={'front':'d0 d1 x y ack notify capture phase'.split(),
     'back':'req0 req1 data0 data1 returned notify take outgoing capture phase'.split()}
COUNT=3002
SCOPE=namedtuple('Wave','k c n s x y label start end inputs traces')
def parse_wave(path,k):
    bits=30 if k=='front'else 23
    keys={};tr=defaultdict(list)
    buf=path.read_text('utf8')
    need(re.search(r'\$timescale\s+1ps\s+\$end',buf)and 'T-2022.06'in buf)
    for line in buf.splitlines():
        if line.startswith('$var '):
            _,ty,w,sym,name,extent,_=line.split()
            if name=='wmprobe':
                need((w,extent)==('17','[16:0]') and sym not in keys)
                keys[sym]=None
            elif name in TOP[k]:
                need(int(w)==bits and extent==f'[{bits-1}:0]'and sym not in keys)
                keys[sym]=name
        elif line.startswith('#'):t=int(line[1:])
        elif line.startswith(('b','B')):
            raw,sym=line.split()
            if sym not in keys:continue
            code=keys[sym]
            s=raw[1:].lower()
            if code is not None:
                a=tr[code]
                if not a or a[-1][1]!=s[-1]:a.append((t,s[-1]))
            else:
                need(len(s)<=17)
                u=s.rjust(17,s[0]if s[0]in'xz'else '0')
                for n,j in enumerate(PROBES):
                    a=tr[j]
                    if not a or a[-1][1]!=u[n]:a.append((t,u[n]))
    need(set(tr)==set(TOP[k]+PROBES))
    return tr
def project(wires,k,u,p,v,previous):
    ispin=k=='front'
    j=(p.n-1)//2-750;y=(p.n-1)%2
    n=(j+750)*4+2*y+1
    need(p.x==0 and p.y==y and p.sg==j)
    r=J.pinview(p,v) if ispin else J.loopview(p,v)
    need(r._replace(row=n)==previous[n-1],k,u,p.n,j,n,r,previous[n-1])
    zero=p.last if ispin else max(p.t0,p.t1)
    begin=p.start
    end=(p.last+p.w0+37500)if ispin else(p.check_t+40000)
    tr={};prior={}
    for name,edges in wires.items():
        lo=bisect_left(edges,(begin,''));hi=bisect_left(edges,(end,''))
        need(lo>0)
        prior[name]=edges[lo-1][1]
        tr[name]=[[t-zero,b]for t,b in edges[lo:hi]]
    ref=['d0','d1']if ispin else['req0','req1']
    need(tr[ref[0]]==[[-max(j,0),'1'],[-max(j,0)+r.w0,'0']])
    need(tr[ref[1]]==[[min(j,0),'1'],[min(j,0)+r.w1,'0']])
    expect=[[t,b]for a,w in [(r.lag,r.high),(r.lag2,r.high2)]if a>=0 for t,b in [(a,'1'),(a+w,'0')]]
    need(tr['notify']==expect,u,j,y,r,tr['notify'])
    if not ispin and not r.unknown:
        for name,amt in [('take',p.ntake),('outgoing',p.nout),('returned',p.nreturn)]:
            need([e[1]for e in tr[name]]==['1','0']*amt,k,u,j,y,name)
    return SCOPE(k,u,p.n,j,0,y,outcome(r),begin-zero,end-zero,prior,tr)
def source(k,write=False):
    folder=FOLDERS[k]
    meta=A.check_files(k,folder)
    pin=k=='front';ref='pin'if pin else'fifo'
    cls=P.Full if pin else R.Record
    name='match1'if pin else'fifo'
    logs=meta['logs']={}
    b=bytearray()
    base=J.getseries()
    for c in ['rtl']+C:
        target=folder/c
        vo=logs[c]=dict(exits=(target/'exits.rpt').read_text().splitlines(),
                         compile_warnings=A.logsummary(target/('compile.log' if c=='rtl'else 'annotate.log')))
        vo['nominal']=A.parse(target/'nominal.log',ref,'nominal',c)[1]
        with (target/'focus1.log').open('rb')as f:need((b'Doing SDF annotation ...... Done'in f.read(100000))==(c!='rtl'))
        if c!='rtl':
            vo['annotation']=A.annotation(target,ref)
            a,data=next(base);need(a==c)
            wires=parse_wave(target/'wave.vcd',k)
        counts=Counter();bad=Counter();viol=Counter()
        for p,v in records(target/'focus1.log',cls,COUNT):
            counts[p.id]+=1;bad[p.id]+=p.bad;viol[p.id]+=v
            if p.id!=0 or c=='rtl':continue
            w=project(wires,k,C.index(c),p,v,data[0,name])
            b.extend((json.dumps(list(w),sort_keys=True,separators=(',',':'))+'\n').encode())
        vo.update(rows=counts,failed=bad,warnings=viol)
    meta.update(columns=list(SCOPE._fields),observations=COUNT*4,decoded_sha256=R.digest(b))
    log=E/(k+'.json');xz=E/(k+'.jsonl.xz')
    if write:log.write_bytes(R.pack(meta));xz.write_bytes(lzma.compress(b,preset=3))
    need(log.read_bytes()==R.pack(meta)and lzma.decompress(xz.read_bytes())==b)
    return meta
def load(k):
    meta=json.loads((E/(k+'.json')).read_bytes())
    b=lzma.decompress((E/(k+'.jsonl.xz')).read_bytes())
    need(R.digest(b)==meta['decoded_sha256']and list(SCOPE._fields)==meta['columns'])
    z={}
    for s in b.splitlines():
        w=SCOPE(*json.loads(s));key=w.c,w.s,w.y
        need(w.k==k and key not in z and 0<=w.c<4 and abs(w.s)<=750)
        need(w.x==0 and 0<=w.y<=1 and w.n==2*(w.s+750)+w.y+1)
        need(set(w.traces)==set(w.inputs)==set(PROBES+TOP[k]))
        z[key]=w
    need(len(z)==meta['observations']==COUNT*4)
    return z
if __name__=='__main__':
    for k in FOLDERS:
        if any(j in sys.argv for j in FOLDERS)and k not in sys.argv:continue
        r=source(k,'--write'in sys.argv)
        print(k,r['decoded_sha256'],r['observations'],flush=True)
        print(load(k)[2,157,0])
