"""Exhaustive upper checks for the 512 ordered masks and all eight widths.

Each configuration gets a fresh support intersection and reset fixed point.
In every run we rebuild the 272-point single-axis named model. Full named
triple products are additionally exercised by verify.py on selected examples.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from itertools import product
import json
import hashlib
import tempfile
import time
from controller import HERE,choose,compile_cpp,replay,demand
from pathlib import Path

def reduce_row(a):
    plan,r=a
    return [*plan['masks'],plan['width'],plan['scheme'],plan['special'],r['codes'],r['pairs'],r['edges'],
            *[r['histogram'].get(str(i),0)for i in range(1,9)]]
def summary(rows):
    layouts=Counter()
    kinds=Counter()
    tallies=[set()for _ in range(9)]
    expected=list(product(range(8),range(8),range(8),range(1,9)))
    demand(len(rows)==len(expected)==4096,'row count')
    for t,v in zip(expected,rows):
        a,b,c,w,scheme,special,codes,pairs,edges,*hist=v
        demand((a,b,c,w)==t,'order')
        p=choose(w,(a,b,c))
        demand((p['scheme'],p['special'],p['codes'])==(scheme,special,codes),'wrong scheme')
        demand(len(hist)==8 and sum(hist)==272**3 and sum((k+1)*n for k,n in enumerate(hist))==pairs and
               hist[w-1]>0 and sum(hist[w:])==0 and edges>=pairs,'bad histogram')
        tallies[w].add(codes)
        if w==3:kinds[scheme]+=1
        layouts[w,scheme,pairs,edges,tuple(hist)]+=1
    demand(kinds==dict(pair=331,restricted=108,standard=73),'distribution')
    return dict(configurations=len(rows),three_by_mask=kinds,counts_per_width=[len(x)for x in tallies[1:]],
        histograms=[dict(width=w,scheme=t,pairs=p,edges=e,histogram=list(h),cases=n) for (w,t,p,e,h),n in sorted(layouts.items())])
def run(exe,workers,output):
    tasks=[choose(w,m)for m in product(range(8),repeat=3)for w in range(1,9)]
    def one(p):return reduce_row((p,replay(exe,plan=p)))
    with ThreadPoolExecutor(max_workers=workers)as pool:
        t0=time.monotonic()
        rows=[]
        with output.open('w',encoding='ascii',newline='\n')as g:
            for i,v in enumerate(pool.map(one,tasks,buffersize=2*workers) if hasattr(pool.map,'__code__') and
                                 'buffersize'in pool.map.__code__.co_varnames else pool.map(one,tasks),1):
                rows.append(v);g.write(json.dumps(v,separators=(',',':'))+'\n')
                if i%128==0:
                    g.flush()
                    print(f'{i}/4096  {time.monotonic()-t0:.1f}s',flush=True)
    return summary(rows)
def read(path=HERE/'evidence'/'all_masks.jsonl'):
    raw=path.read_bytes()
    return dict(**summary([json.loads(s)for s in raw.splitlines()]),sha256=hashlib.sha256(raw).hexdigest())
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--write',action='store_true',help='regenerate local evidence')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory()as tmp:
        out=Path(tmp)/'all_masks.jsonl'
        table=HERE/'evidence'/out.name
        result=run(compile_cpp('replay.cpp',tmp),args.jobs,out)
        if args.write:table.write_bytes(out.read_bytes())
        else:demand(table.read_bytes()==out.read_bytes(),'replay differs')
        print(json.dumps(read(),indent=1))
if __name__=='__main__':main()
