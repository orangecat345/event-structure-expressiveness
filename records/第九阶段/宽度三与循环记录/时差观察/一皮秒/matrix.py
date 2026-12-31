"""Equal workloads on 30 R04 columns. The eight named, source-matched
columns have separate closed-loop and streaming evidence as well.
The compact records include all 30 columns to audit the comparison class.
"""
from itertools import product
from collections import Counter,defaultdict,namedtuple
from bisect import bisect_left
import csv,hashlib,json,lzma,re,sys,struct
from pathlib import Path
import readout as A, margins as M, matrixbuild as G
from readout import R,P,E,vm,need
from joint import Read
C=M.C
FOLDER=A.HERE/'tiles_r5'
GRID=tuple(G.rows())
FOCUS=tuple(G.rows(True))
JOBS={'gridA':GRID[:13500],'gridB':GRID[13500:],'focus1':FOCUS}
NAMES=(P.PINS/'map.json')
META=E/'matrix.json'
DATA=E/'matrix.xz'
# Time fields are signed picoseconds. Columns that leave the monitor with
# an unmatched edge retain its -1 width. X counts and warnings are explicit.
ST=struct.Struct('<iiiiBBBBHHBH')
Core=namedtuple('Core','lag high lag2 high2 rises falls toggle sample unknown protocol bad warnings')
def offset(r):return r.off-abs(r.sg)if r.mode==6 else -1
def values(p,v):return Core(p.lag,p.width,p.lag2,p.width2,p.rs,p.fs,p.tog,p.samp,p.unknown,p.protocol,p.bad,v)
def validation(p,v,row):
    w,d,s,b=row
    need((p.sg,p.w0,p.w1,p.x,p.y)==(s,w,w,b%2,b//2))
    need((p.mode,p.off)==((7,0)if d<0 else (6,d+abs(s))))
    need(p.last-p.start==abs(s))
    if not(p.bad or v):
        need(not p.protocol and not p.unknown and p.rs==p.fs==p.tog==p.par==p.samp==1 and p.lag>=0 and p.width>0)
def costs():
    maps=json.loads(NAMES.read_bytes())
    results=R.ROOT.parent.parent/'results'
    files={k:results/(k+'.csv')for k in ('area','r06','r09')}
    tables={k:list(csv.DictReader(p.read_text('utf8').splitlines()))for k,p in files.items()}
    names={}
    for i in range(30):
        m=maps[str(i)]
        area,=[r for r in tables['area']if r['name']==m['name']]
        need(area['sha256']==m['sha256'])
        el=names[i]=dict(name=m['name'],area=area['area'],cells=int(area['cells']),sha256=m['sha256'])
        if i in M.COMMON:
            def cols(k):return [r for r in tables[k]if r['variant']==m['name']and r['corner']in C]
            a=cols('r06');b=cols('r09')
            need(sorted(r['corner']for r in a)==sorted(r['corner']for r in b)==sorted(C))
            risk=sum(int(r['bad_or_violation'])for r in a)
            stream=sum(int(r['failures'])for r in b)
            need(sum(int(r['n'])for r in a)==6144 and sum(int(r['batches'])for r in b)==108)
            el['old_checks']=dict(terminal=risk,stream=stream,stream_violations=sum(int(r['violations'])for r in b),
                        margin=min(int(r['margin'])for r in a))
    return dict(files={k:vm.digest(p.read_bytes())for k,p in files.items()},map_sha=vm.digest(NAMES.read_bytes()),variants=names)
def check_wave(folder,items):
    data=(folder/'wave.vcd').read_text(encoding='utf8',errors='strict')
    z={}
    for i,tests in items.items():
        wires=A.tracebits(data,'pin',i)
        ok=0;summary=Counter()
        for p,v in tests:
            start=p.start;last=p.last
            end=start+max(abs(p.sg)+p.w0,p.off)+20000
            traces={};prior={};after={}
            for name,ws in wires.items():
                a=bisect_left(ws,(start,''));b=bisect_left(ws,(end,''))
                need(a>0)
                prior[name]=ws[a-1][1];after[name]=ws[b-1][1]
                traces[name]=[(t-last,bit)for t,bit in ws[a:b]]
            x=-max(p.sg,0);y=min(p.sg,0)
            need(traces['d0']==[(x,'1'),(x+p.w0,'0')] and traces['d1']==[(y,'1'),(y+p.w1,'0')])
            need(prior['x']==str(p.x^(p.mode==6)) and prior['y']==str(p.y))
            need(traces['x']==([(offset(p),str(p.x))]if p.mode==6 else[])and not traces['y'])
            summary['inputs']+=1
            if not(p.unknown or v):
                need(traces['notify']==[(t,bit) for s,w in [(p.lag,p.width),(p.lag2,p.width2)]
                    if s>=0 for t,bit in [(s,'1'),(s+w,'0')]],i,p.n,traces['notify'])
                need((after['capture']==str(p.x))==bool(p.samp))
                summary['known_outputs']+=1
            else:summary['uncertain']+=1
            if not(p.bad or v):ok+=1
        z[i]=dict(summary,passed=ok)
    return z
def source(write=False):
    need(G.make()==G.DST.read_bytes()and G.document()==G.LOCK.read_bytes())
    meta=A.check_files('tiles',FOLDER)
    meta.update(costs())
    meta['grid']=dict(order=['corner','input','variant'],fields=Core._fields,
               record=ST.format,sha256=vm.digest(G.document()),cases=len(GRID),variants=30)
    waves={};b=bytearray();logs=meta['logs']={}
    for c in ['rtl']+C:
        folder=FOLDER/c
        log=logs[c]=dict(exits=(folder/'exits.rpt').read_text().splitlines(),
            compile_warnings=A.logsummary(folder/('compile.log'if c=='rtl'else 'annotate.log')))
        if c!='rtl':log['annotation']=A.annotation(folder,'pin')
        log['nominal']=A.parse(folder/'nominal.log','pin','nominal',c)[1]
        saved={i:[]for i in (0,3,6,12,16)}
        replay={}
        for job,grid in JOBS.items():
            file=folder/(job+'.log')
            with file.open('rb')as f:txt=f.read(100000)
            need((b'Doing SDF annotation ...... Done'in txt)==(c!='rtl'),c,job)
            stats=[Counter()for i in range(30)]
            tile=bytearray(ST.size*30*len(grid))
            focus=job=='focus1'
            for p,v in M.records(file,P.Full,len(grid)):
                row=grid[p.n-1];validation(p,v,row)
                a=stats[p.id]
                a['bad']+=p.bad;a['bad_or_warning']+=int(bool(p.bad or v));a['unknown']+=int(bool(p.unknown))
                a['violating_rows']+=int(bool(v));a['violations']+=v
                if c=='rtl':continue
                key=(p.id,row)
                val=values(p,v)
                if not focus:
                    if row[0]in G.CHECK and row[2]in G.TIMES and row[3]==1:
                        need(key not in replay);replay[key]=val
                    at=((p.n-1)*30+p.id)*ST.size
                    ST.pack_into(tile,at,*val)
                else:
                    need(replay.pop(key)==val,c,p,job)
                    if p.id in saved:saved[p.id].append((p,v))
            log[job]=stats
            if c!='rtl' and not focus:b.extend(tile)
        need(not replay)
        if c!='rtl':log['wave']=check_wave(folder,saved)
    meta['decoded_sha256']=vm.digest(b)
    need(len(b)==len(GRID)*30*len(C)*ST.size)
    if write:
        DATA.write_bytes(lzma.compress(b,preset=3))
        META.write_bytes(R.pack(meta))
    need(lzma.decompress(DATA.read_bytes())==b and META.read_bytes()==R.pack(meta))
    return meta
def load():
    m=json.loads(META.read_bytes());g=m['grid']
    need(g['order']==['corner','input','variant']and list(Core._fields)==g['fields']and g['record']==ST.format)
    need(G.make()==G.DST.read_bytes()and G.document()==G.LOCK.read_bytes())
    need(g['sha256']==vm.digest(G.document())and g['cases']==len(GRID)==27000 and g['variants']==30)
    b=lzma.decompress(DATA.read_bytes())
    need(vm.digest(b)==m['decoded_sha256'] and len(b)==len(C)*len(GRID)*30*ST.size)
    return m,b
def item(b,c,row,i):
    need(0<=c<4 and 0<=row<len(GRID)and 0<=i<30)
    return Core(*ST.unpack_from(b,((c*len(GRID)+row)*30+i)*ST.size))
if __name__=='__main__':
    m=source('--write'in sys.argv)
    print(m['decoded_sha256'],len(GRID)*30*4,flush=True)
    for c in C:print(c,[sum(m['logs'][c][j][i]['bad_or_warning']for j in ['gridA','gridB'])for i in M.COMMON],m['logs'][c]['wave'])
