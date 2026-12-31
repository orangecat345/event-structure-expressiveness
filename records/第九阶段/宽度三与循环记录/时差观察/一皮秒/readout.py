"""Re-extract the calibrated records from the two fresh VCS runs.
One transaction record per DUT column. The working logs remain private.
"""
from pathlib import Path
from collections import defaultdict,Counter,namedtuple
from itertools import product
import json,lzma,hashlib,re,sys
import vm
import transfer as T
from meter import need
R=T.fifo
P=T.pins
E=vm.BASE/'evidence'
HERE=vm.BASE/'local'
D={'pin':HERE/'pin_r1','fifo':HERE/'fifo_r2'}
COUNT={'late1':4808,'pulse1':5400,'gap1':12024,'skew1':6004}
def check_files(kind,folder):
    b=(folder/'dense.sha256').read_bytes()
    h={f:t for t,f in (s.split('  ',1)for s in b.decode().splitlines())}
    need(set(h)==set(vm.selection(kind)))
    for f,d in h.items():
        with (folder/f).open('rb') as h0:need(hashlib.file_digest(h0,'sha256').hexdigest()==d,f)
    g,files,send=vm.inputs(kind)
    need((folder/'snapshot.sha256').read_bytes()==vm.manifest(files))
    need((folder/'sent.sha256').read_bytes()==send['sent.sha256'])
    need(int((folder/'status.txt').read_text())==0)
    need('DENSE_READY'in(folder/'progress.txt').read_text())
    return dict(outputs=h,inputs={k:vm.digest(v)for k,v in files.items()},
                changed={k:vm.digest(v)for k,v in send.items()})
def annotation(folder,kind):
    s=(folder/'sdfAnnotateInfo').read_text()
    def field(a):
        return int(re.search(r'#\s+'+re.escape(a)+r'\s*=\s*([0-9]+)',s)[1])
    data={k:field(k)for k in ('IOPATH','INTERCONNECT','TIMINGCHECK(ALL)','IOPATH Delays',
         'INTERCONNECT(MSID)','Timing Checks','Negative Tchecks','Annotated instances','Total instances')}
    x=tuple(data.values())
    need(x[:3]==x[3:6]==((1477,726,1088)if kind=='pin'else(5125,2974,3113)))
    return data
def logsummary(path):
    text=path.read_text(encoding='utf8',errors='replace')
    need('Error-['not in text and not re.search(r'^Error:',text,re.M))
    return dict(Counter(re.findall(r'Warning-\[([^\]]+)\]',text)))
def parse(path,kind,job,corner):
    prefix='TX,' if kind=='pin'else'LOOP,'
    cls=P.Full if kind=='pin'else R.Record
    n=30 if kind=='pin'else 23
    cur=Counter();warn=Counter();counts=Counter();bad=Counter();totals={}
    end=False;sdf=False;fatal=False
    rows=[]
    for line in path.open('r',encoding='utf8',errors='replace'):
        if line.startswith(prefix):
            a=line.split(',',5)
            number,i=int(a[2]),int(a[1])
            counts[i]+=1
            need(counts[i]==number,i,number)
            bad[i]+=int(line.rsplit(',',2)[1]if kind=='pin'else line.split(',')[30])
            if i==0 or (kind=='fifo'and i in(3,8)):
                r=cls(*map(int,line.split(',')[1:]))
                rows.append((r,cur[i]))
            cur[i]=0
        elif 'Timing violation in 'in line:
            x=re.search(r'in bench\.dut\.[A-Za-z0-9]+_(\d+)(?:\.|\s|$)',line)
            need(x is not None)
            i=int(x[1]);cur[i]+=1;warn[i]+=1
        elif line.startswith('TOTAL,'):
            i,a,b=map(int,line.split(',')[1:])
            need(i not in totals)
            totals[i]=a,b
        elif 'Doing SDF annotation ...... Done' in line:sdf=True
        elif 'BENCH_DONE'in line:end=True
        elif 'Fatal:' in line:fatal=True
    need(sdf==(corner!='rtl'))
    need(set(totals)==set(range(n)) and not any(cur.values()))
    expected={'focus1':148 if kind=='pin'else 271,'nominal':16,**COUNT}[job]
    need(all(t==(counts[i],bad[i]) and t[0]==expected for i,t in totals.items()),job,corner)
    for i in set(r.id for r,v in rows):
        need(sum(r.bad for r,v in rows if r.id==i)==bad[i])
        need(sum(v for r,v in rows if r.id==i)==warn[i])
    if job=='nominal' and corner!='rtl':
        need(end!=fatal)
    else:need(end and not fatal)
    if job=='nominal'and corner=='rtl':need(not any(bad.values()))
    return rows,dict(expected=expected,done=end,fatal=fatal,annotated=sdf,
        totals=[a for i,a in sorted(totals.items())],warnings=dict(warn))
def project(q,v,c):
    if isinstance(q,P.Full):
        return P.convert(c,q,v)
    t=q
    need(t.r0==t.r1==t.b0==t.b1==1)
    return R.View(c,R.NAMES[t.id],t.n,t.mode,t.sg,t.t1-t.t0,t.x,t.y,t.w0,t.w1,t.lag,t.width,
        t.lag2,t.width2,t.rs,t.ntake,t.nout,t.nreturn,t.unknown,v,t.bad)
def check_grid(y,job):
    if job=='skew1':
        need({(p.drive,p.x,p.y) for p in y}==set(product(range(-750,751),range(2),range(2))))
        for p in y:
            shift=int(p.design=='set0d0'and p.corner==R.CORNERS[1])
            need(p.width+shift==p.width1 and p.drive-shift==p.skew)
            need(p.width==T.REF[p.corner])
    else:
        if job=='late1':
            need({(p.offset,p.x,p.y)for p in y if p.mode==6}==set(product(range(1201),range(2),range(2))))
            need({(p.x,p.y)for p in y if p.mode==1}==set(product(range(2),repeat=2)))
            need(all(not p.skew and p.width==p.width1==2000 for p in y))
        elif job=='pulse1':
            need({(p.width,p.skew,p.x,p.y)for p in y}==set(product(range(50,500),(-10000,0,10000),range(2),range(2))))
            need(all(p.mode==5 and p.width==p.width1 for p in y))
        elif job=='gap1':
            obs={(max(0,abs(p.skew)-(p.width if p.skew>0 else p.width1)),p.skew>0,p.x,p.y,
                (p.width,p.width1)if p.skew>0 else(p.width1,p.width))for p in y}
            need(obs==set(product(range(501),[True,False],range(2),range(2),[(500,500),(1000,2000),(2000,500)])))
    need(len(y)==COUNT[job] and [r.row for r in y]==list(range(1,COUNT[job]+1)))
def source(kind):
    folder=D[kind]
    meta=check_files(kind,folder)
    logs={}
    payload=[]
    for c in ['rtl']+R.CORNERS:
        k=folder/c
        audit=logs[c]={}
        audit['compile_warnings']=logsummary(k/('compile.log'if c=='rtl'else'annotate.log'))
        audit['exits']=(k/'exits.rpt').read_text().splitlines()
        if c!='rtl':audit['sdf']=annotation(k,kind)
        for job in ['nominal']+vm.JOBS[kind]:
            rows,summary=parse(k/(job+'.log'),kind,job,c)
            audit[job]=summary
            if job in COUNT and c!='rtl':
                for r,v in rows:payload.append((job,project(r,v,c)))
            if job=='focus1'and c!='rtl':
                audit['waves']=waveform(k/'wave.vcd',kind,rows,c)
    meta['logs']=logs
    stream=''.join(json.dumps([j,list(r)],separators=(',',':'))+'\n'for j,r in payload).encode()
    meta['observations']=len(payload)
    meta['decoded_sha256']=vm.digest(stream)
    meta['columns']=list(P.Pin._fields if kind=='pin'else R.View._fields)
    return R.pack(meta),stream
def stored(kind):
    meta=json.loads((E/(kind+'.json')).read_bytes())
    cls=P.Pin if kind=='pin'else R.View
    need(meta['columns']==list(cls._fields))
    b=lzma.decompress((E/(kind+'.jsonl.xz')).read_bytes())
    need(vm.digest(b)==meta['decoded_sha256'])
    rows=defaultdict(list)
    for line in b.splitlines():
        j,p=json.loads(line)
        r=cls(*p)
        rows[j,r.corner,'raw'if kind=='pin'else r.design].append(r)
    need(sum(map(len,rows.values()))==meta['observations'])
    for (j,c,d),y in rows.items():check_grid(y,j)
    designs=['raw']if kind=='pin'else list(R.NAMES.values())
    jobs=[i for i in vm.JOBS[kind]if i in COUNT]
    need(set(rows)==set(product(jobs,R.CORNERS,designs)))
    return meta,rows
def recall(kind,write=False):
    meta,b=source(kind)
    a=E/(kind+'.json')
    f=E/(kind+'.jsonl.xz')
    if write:
        E.mkdir(exist_ok=True)
        a.write_bytes(meta);f.write_bytes(lzma.compress(b))
    need(meta==a.read_bytes()and b==lzma.decompress(f.read_bytes()))
    return stored(kind)

def tracebits(data,kind,id):
    width=30 if kind=='pin'else 23
    watch=['d0','d1','x','y','notify','capture','phase','ack','dout']
    if kind=='fifo':watch+=['take','outgoing','returned','req0','req1']
    keys={};events=defaultdict(list)
    need(re.search(r'\$timescale\s+1ps\s+\$end',data))
    for line in data.splitlines():
        if line.startswith('$var '):
            _,ty,w,sym,name,extent,_=line.split()
            if name not in watch:continue
            need(int(w)==width and extent==f'[{width-1}:0]')
            keys[sym]=name
        elif line.startswith('#'):t=int(line[1:])
        elif line[:1]in('b','B'):
            bits,sym=line[1:].split()
            if sym not in keys:continue
            w=events[keys[sym]]
            value=bits[-1-id] if len(bits)>id else bits[0] if bits[0]in'xXzZ'else'0'
            value=value.lower()
            if not w or w[-1][1]!=value:w.append((t,value))
    need(set(keys.values())==set(watch))
    return events
def waveform(file,kind,rows,corner):
    from bisect import bisect_left
    data=file.read_text(encoding='utf8',errors='strict')
    out={}
    for id in ([0]if kind=='pin'else R.NAMES):
        events=tracebits(data,kind,id)
        picks={};count=0;ok=0
        for z,warn in rows:
            if z.id!=id:continue
            count+=1
            if kind=='pin':
                zero=z.start
                end=zero+z.w0+20000
            else:
                zero=max(z.t0,z.t1)
                end=z.check_t+40000
            trace={};prior={};last={}
            for name,w in events.items():
                l=bisect_left(w,(z.start,''));j=bisect_left(w,(end,''))
                need(l>0)
                prior[name]=w[l-1][1]; last[name]=w[j-1][1]
                trace[name]=[(t-zero,v)for t,v in w[l:j]]
            if kind=='pin':
                need(z.sg==0 and z.w0==z.w1==2000)
                need(trace['d0']==trace['d1']==[(0,'1'),(2000,'0')])
                need(prior['x']==str(z.x^(z.mode==6)) and prior['y']==str(z.y))
                need(trace['x']==([(z.off,str(z.x))]if z.mode==6 else[])and not trace['y'])
                need((last['capture']==str(z.x))==bool(z.samp))
                need(last['capture']=='x' if z.unknown else last['capture']in '01')
                view=project(z,warn,corner)
                label=T.record(view).answer
                key=(z.mode,z.off,z.x,z.y)
            else:
                view=project(z,warn,corner)
                label=R.cls(view)
                need(trace['req0']==[(z.t0-zero,'1'),(z.t0-zero+z.w0,'0')])
                need(trace['req1']==[(z.t1-zero,'1'),(z.t1-zero+z.w1,'0')])
                if not z.unknown:
                    for name,amount in [('take',z.ntake),('outgoing',z.nout),('returned',z.nreturn)]:
                        edge=trace[name]
                        need([v for t,v in edge]==['1','0']*amount,(z.n,name,amount,edge))
                key=(z.sg,z.x,z.y)
            need(trace['notify']==[(t,v)for lag,width in [(z.lag,z.width),(z.lag2,z.width2)]
                if lag>=0 for t,v in [(lag,'1'),(lag+width,'0')]],'notify',id,corner,z.n,trace['notify'])
            ok+=int(not z.unknown)
            if kind=='pin':
                pick=z.mode==1 or z.off in (1200,240,241,242,244,245,246,249,250,252,253,574,575,588,590,599,600,601,602,603,604,605)
            else:pick=z.sg in (375,400,425,475,500,525,575,600)
            if pick:
                fields=['d0','d1','x','notify','dout','capture','phase']if kind=='pin'else ['req0','req1','notify','take','outgoing','returned','ack']
                picks[z.n]=dict(zero=zero,key=key,label=label,edges={t:trace[t]for t in fields},
                        x_start=prior['x'],x_final=last['x'],y=last['y'],sample=last['capture'])
        out[id]=dict(rows=count,without_x=ok,examples=picks)
    return out
if __name__=='__main__':
    kinds=[k for k in D if k in sys.argv]or list(D)
    for kind in kinds:
        meta,rows=recall(kind,'--write'in sys.argv)
        print(kind,meta['observations'],meta['decoded_sha256'])
