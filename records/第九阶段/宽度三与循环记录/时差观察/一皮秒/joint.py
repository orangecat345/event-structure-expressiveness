"""Replay exact request-level words and orthogonal stress controls.
The four scans at each corner are independent, with a fresh cold reset
before every transaction. All raw logs stay outside the portable evidence.
"""
import os,sys,json,lzma,re
from pathlib import Path
from collections import Counter,defaultdict,namedtuple
from bisect import bisect_left
import readout as A
from readout import T,P,E,R,need,vm
import margins as M
C=M.C
FOLDER=A.HERE/'match_r3'
EXPECTED=6004
JOBS=('match1','width1','data1','joint1')
META=E/'match.json'
PIN=E/'match.jsonl.xz'
FIFO=E/'loop8.jsonl.xz'
Read=namedtuple('Read','id row s w0 w1 x y changed lag high lag2 high2 rises falls toggle sample unknown protocol bad warnings')
Loop=namedtuple('Loop','id row s w0 w1 x y lag high lag2 high2 rises falls takes outputs returns unknown protocol bad warnings fire')
def identifier(i):
    n=i-1
    return n//4-750,n%2,(n//2)%2
def verify_input(kind,p,bench,ref):
    j,x,y=identifier(p.row)
    a,b,shift=ref['binding']
    if kind in ('fifo','match1'):
        need((p.s,p.w0,p.w1,p.x,p.y)==(j+shift,a,b,x,y),kind,p.id,p.row,ref)
        if kind=='match1':need(p.changed==-1)
    else:
        w=2000 if kind=='data1'else ref['pulse']
        d=-1 if kind=='width1' else ref['data']
        need((p.s,p.w0,p.w1,p.x,p.y,p.changed)==(j,w,w,x,y,d),kind,p.id,p.row,ref)
    # A timing violation can leave a monitor stuck at X. Keep the raw
    # unmatched rise (high = -1), never treat it as a completed pulse.
    if not p.unknown:need(p.rises==p.falls and p.rises in (0,1,2),kind,p)
    else:need(p.bad,kind,p)
    if p.rises!=p.falls:
        need(kind=='match1'and bench==3 and p.unknown and p.warnings and p.bad,kind,p)
        need((p.id==2 and (p.rises,p.falls,p.high)==(1,0,-1))or
             (p.id in (12,13,16)and(p.rises,p.falls)==(2,3)),p)
def pinview(x,w):
    h=x.off-abs(x.sg)if x.mode==6 else -1
    return Read(x.id,x.n,x.sg,x.w0,x.w1,x.x,x.y,h,x.lag,x.width,x.lag2,x.width2,
            x.rs,x.fs,x.tog,x.samp,x.unknown,x.protocol,x.bad,w)
def loopview(p,v):
    return Loop(p.id,p.n,p.t1-p.t0,p.w0,p.w1,p.x,p.y,p.lag,p.width,p.lag2,p.width2,
            p.rs,p.fs,p.ntake,p.nout,p.nreturn,p.unknown,p.protocol,p.bad,v,p.sample_t-max(p.t0,p.t1))
def projected(p,v,job):
    if job=='fifo':return loopview(p,v)
    need(p.mode==(6 if job in ('data1','joint1')else 7))
    return pinview(p,v)
def make_data(limits,job,c,u):
    fifo=job=='fifo'
    items={v:k for k,v in M.COMMON.items()} if fifo else {i:i for i in M.COMMON}
    cls=R.Record if fifo else P.Full
    path=(A.D['fifo']/c/'skew1.log')if fifo else(FOLDER/c/(job+'.log'))
    for p,w in M.records(path,cls,EXPECTED):
        if p.id not in items:continue
        i=items[p.id]
        r=projected(p,w,job)
        verify_input(job,r,u,limits[i][c])
        yield (u,job,list(r))
def waves(c,limits):
    data=(FOLDER/c/'wave.vcd').read_text(encoding='utf8',errors='strict')
    seq=defaultdict(list)
    # Read raw and fixed-buffer set0d0 from the dedicated trace, not the scan.
    for p,v in M.records(FOLDER/c/'focus1.log',P.Full,3002):
        if p.id in (0,3):seq[p.id].append((p,v))
    out={}
    for i in (0,3):
        wires=A.tracebits(data,'pin',i)
        z=limits[i][c];a,b,h=z['binding']
        retained={}
        for p,warning in seq[i]:
            j=(p.n-1)//2-750
            if p.n%2:
                need((p.mode,p.sg,p.w0,p.w1,p.x,p.y)==(7,j+h,a,b,0,1))
            else:
                need((p.mode,p.sg,p.w0,p.w1,p.x,p.y,p.off)==(6,j,z['pulse'],z['pulse'],1,0,abs(j)+z['data']))
            start=p.start;last=p.last
            need(last-start==abs(p.sg))
            end=start+max(p.w0+max(-p.sg,0),p.w1+max(p.sg,0),p.off)+20000
            trace={};prior={};after={}
            for name,w in wires.items():
                l=bisect_left(w,(start,''));r=bisect_left(w,(end,''))
                need(l>0)
                prior[name]=w[l-1][1];after[name]=w[r-1][1]
                trace[name]=[(t-last,b)for t,b in w[l:r]]
            x=-max(p.sg,0);y=min(p.sg,0)
            need(trace['d0']==[(x,'1'),(x+p.w0,'0')] and trace['d1']==[(y,'1'),(y+p.w1,'0')])
            need(prior['x']==str(p.x^(p.mode==6)) and prior['y']==str(p.y))
            need(trace['x']==([(z['data'],'1')]if p.mode==6 else[])and not trace['y'])
            expect=[(t,s)for lag,w in [(p.lag,p.width),(p.lag2,p.width2)]
                    if lag>=0 for t,s in [(lag,'1'),(lag+w,'0')]]
            need(trace['notify']==expect,c,i,j,p.n,trace['notify'],expect)
            need((after['capture']==str(p.x))==bool(p.samp))
            if j in (0,-161,157,158,160,161,162,164,165,300,386,400,405,406,410,500,524,585):
                names=['d0','d1','x','notify','capture','phase']
                retained[p.n]=dict(j=j,mode=p.mode,sample=after['capture'],edges={k:trace[k]for k in names},bad=p.bad,warnings=warning)
        out[i]=dict(rows=len(seq[i]),picks=retained)
    return out
def source(write=False):
    meta=A.check_files('match',FOLDER)
    raw=A.check_files('fifo',A.D['fifo'])
    meta['paired_fifo_archive']=R.digest((A.D['fifo']/'dense.sha256').read_bytes())
    limits={int(k):v for k,v in json.loads(M.FILE.read_bytes()).items()}
    need(set(limits)==set(M.COMMON))
    for k,p in M.entries().items():need(all(limits[k][n]==v for n,v in p.items()))
    logs={}
    for c in ['rtl']+C:
        folder=FOLDER/c
        ctl=logs[c]={}
        ctl['exits']=(folder/'exits.rpt').read_text().splitlines()
        ctl['compile_warnings']=A.logsummary(folder/('compile.log'if c=='rtl'else'annotate.log'))
        ctl['nominal']=A.parse(folder/'nominal.log','pin','nominal',c)[1]
        for j in vm.JOBS['match']:
            text=(folder/(j+'.log')).read_text('utf8',errors='replace')
            need('BENCH_DONE'in text and 'Fatal:'not in text)
            need(('Doing SDF annotation ...... Done'in text)==(c!='rtl'))
            r={int(m[1]):[int(m[2]),int(m[3])]for m in re.finditer(r'^TOTAL,(\d+),(\d+),(\d+)',text,re.M)}
            need(set(r)==set(range(30))and all(q[0]==(3002 if j=='focus1'else EXPECTED)for q in r.values()))
            ctl[j]=r
        if c!='rtl':
            ctl['annotation']=A.annotation(folder,'pin')
            ctl['wave']=waves(c,limits)
    meta['logs']=logs
    for name,f,jobs in [('pin',PIN,JOBS),('fifo',FIFO,['fifo'])]:
        b=bytearray();nn=0
        for u,c in enumerate(C):
            for j in jobs:
                for item in make_data(limits,j,c,u):
                    b.extend((json.dumps(item,separators=(',',':'))+'\n').encode())
                    nn+=1
        need(nn==len(C)*len(M.COMMON)*EXPECTED*len(jobs))
        meta[name]=dict(records=nn,decoded_sha256=R.digest(b),columns=list((Loop if name=='fifo'else Read)._fields))
        if write:f.write_bytes(lzma.compress(b,preset=3))
        need(lzma.decompress(f.read_bytes())==b)
    if write:META.write_bytes(R.pack(meta))
    need(META.read_bytes()==R.pack(meta))
    return meta
def getseries():
    meta=json.loads(META.read_bytes())
    limits=json.loads(M.FILE.read_bytes())
    for u,c in enumerate(C):
        z=defaultdict(list)
        for name,f,jobs in [('pin',PIN,JOBS),('fifo',FIFO,['fifo'])]:
            cls=Loop if name=='fifo'else Read
            need(list(cls._fields)==meta[name]['columns'])
            b=lzma.decompress(f.read_bytes())
            need(R.digest(b)==meta[name]['decoded_sha256'])
            # The four equal-sized corner blocks are in index order.
            items=b.splitlines()
            need(len(items)==meta[name]['records'])
            size=EXPECTED*len(M.COMMON)*len(jobs)
            for line in items[size*u:size*(u+1)]:
                v,j,a=json.loads(line)
                need(u==v and j in jobs)
                r=cls(*a)
                k=r.id if name=='pin'else {v:k for k,v in M.COMMON.items()}[r.id]
                need(r.row==len(z[k,j])+1)
                verify_input(j,r,u,limits[str(k)][c])
                z[k,j].append(r)
        need(len(z)==40 and all(len(v)==EXPECTED for v in z.values()))
        yield c,z
if __name__=='__main__':
    meta=source('--write'in sys.argv)
    print(meta['pin'],meta['fifo'])
