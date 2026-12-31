"""Corner-specific pulse and data summaries on the 1 ps pin platform."""
from collections import Counter,defaultdict
from pathlib import Path
import json,sys,re
import readout as A
from readout import R,P,E,need
COMMON={0:0,1:1,2:2,3:3,6:4,12:5,13:6,16:7}
C=R.CORNERS
FILE=E/'limits.json'
def records(file,cls,count):
    warnings=Counter();n=Counter();bad=Counter();totals={};end=False
    prefix='TX,'if cls==P.Full else'LOOP,'
    for line in file.open('r',encoding='utf8',errors='replace'):
        if line.startswith(prefix):
            r=cls(*map(int,line.split(',')[1:]))
            n[r.id]+=1
            bad[r.id]+=r.bad
            need(n[r.id]==r.n)
            yield r,warnings[r.id]
            warnings[r.id]=0
        elif 'Timing violation in' in line:
            f=re.search(r'in bench\.dut\.[a-zA-Z0-9]+_(\d+)(?:\.|\s|$)',line)
            need(f is not None)
            warnings[int(f[1])]+=1
        elif line.startswith('TOTAL,'):
            k,x,y=map(int,line.split(',')[1:])
            need(k not in totals)
            totals[k]=x,y
        elif 'BENCH_DONE'in line:end=True
        elif 'Fatal:'in line:raise ValueError(line)
    need(end and not any(warnings.values()))
    need(set(totals)==set(range(30 if prefix=='TX,'else 23)))
    need(all(x==n[k]==count and y==bad[k]for k,(x,y)in totals.items()))
def entries():
    src=json.loads((P.PINS/'map.json').read_bytes())
    dst=json.loads((R.ROOT/'map.json').read_bytes())
    out={}
    for k,j in COMMON.items():
        a,b=src[str(k)],dst[str(j)]
        need(a['name']==b['name']and a['sha256']==b['sha256'])
        out[k]=dict(id=k,id_fifo=j,name=a['name'],sha256=a['sha256'])
    return out
def evaluate():
    out=entries()
    for c in C:
        narrow=defaultdict(lambda:defaultdict(list))
        late=defaultdict(lambda:defaultdict(list))
        sample=defaultdict(list)
        failed=Counter()
        base=A.D['pin']/c
        for p,v in records(base/'pulse1.log',P.Full,5400):
            if p.id not in COMMON:continue
            narrow[p.id,p.sg][p.w0].append(bool(p.bad or v))
        for p,v in records(base/'late1.log',P.Full,4808):
            if p.id not in COMMON or p.mode!=6:continue
            late[p.id,p.x][p.off].append(bool(p.bad or v))
        for p,v in records(base/'gap1.log',P.Full,12024):
            if p.id not in COMMON:continue
            if p.bad or v:failed[p.id]+=1
        for p,v in records(A.D['fifo']/c/'skew1.log',R.Record,6004):
            if p.id in COMMON.values():sample[p.id].append((p,v))
        for i,j in COMMON.items():
            t=sample[j]
            width={(r.w0,r.w1,r.t1-r.t0-r.sg)for r,v in t}
            need(len(width)==1)
            stats=out[i][c]=dict(binding=width.pop())
            for pos in (-10000,0,10000):
                risks=narrow[i,pos]
                need(set(risks)==set(range(50,500))and all(len(v)==4 for v in risks.values()))
                threshold=max([k+1 for k,v in risks.items()if any(v)]+[50])
                stats['pulse'+str(pos)]=threshold
            stats['pulse']=max(stats['pulse'+str(z)]for z in (-10000,0,10000))
            for x in range(2):
                risks=late[i,x]
                need(set(risks)==set(range(1201))and all(len(v)==2 for v in risks.values()))
                stats['data'+str(x)]=min([k-1 for k,v in risks.items()if any(v)]+[1200])
            stats['data']=min(stats['data0'],stats['data1'])
            stats['gap_failed']=failed[i]
            stats['fifo_failed']=sum(bool(r.bad or v)for r,v in t)
            if not stats['fifo_failed']:
                stats['max_take']=max(r.sample_t-max(r.t0,r.t1)for r,v in t)
                stats['min_width']=min(r.width for r,v in t)
    return out
def run(write=False):
    d=evaluate()
    if write:FILE.write_bytes(R.pack(d))
    need(FILE.read_bytes()==R.pack(d))
    return d
if __name__=='__main__':
    for k,z in run('--write'in sys.argv).items():
        print(k,z['name'],[tuple(z[c][u]for u in ['pulse','data','gap_failed','fifo_failed'])for c in C])
