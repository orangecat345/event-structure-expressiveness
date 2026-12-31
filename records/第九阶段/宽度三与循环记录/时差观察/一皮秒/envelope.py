"""Prices for rectangular contracts on the finite, predeclared common grid.
Each record is indexed by (corner, pulse, change, skew, bit pair, column).
A contract allows every corner, skew and pair and takes all w >= P, -1 <= d <= D.
The stress sets need not be monotone: every included record is checked.
"""
from collections import Counter,defaultdict
from decimal import Decimal
from itertools import product
import sys,json
import matrix as A
from matrix import C,E,R,need,G,GRID,ST,JOBS
F=E/'quotes.json'
W,D=G.WIDTH,G.DELTA
NAMES=list(range(30))
def describe(row):return dict(zip(('width','change','skew','x','y'),(*row[:3],row[3]%2,row[3]//2)))
def status(sample):
    if sample.unknown or sample.warnings:
        return '?'if sample.unknown and sample.warnings else 'W' if sample.warnings else 'X'
    if not sample.bad:
        need(sample.rises==sample.falls==sample.toggle==sample.sample==1 and not sample.protocol)
        return '1'
    if sample.protocol:return 'P'
    if sample.rises==0:return 'M'
    if sample.rises==2 and sample.toggle==2:return '2'
    if sample.rises==1 and sample.toggle==1 and not sample.sample:return 'D'
    return 'O'
def make_rect(bad):
    grid=[[(0,None)for d in D]for w in W]
    for j in range(len(D)):
        n=0;first=None
        for i in reversed(range(len(W))):
            p=W[i],D[j];n+=bad.get(p,0)
            if bad.get(p,0):first=p
            x,y=grid[i][j-1]if j else(0,None)
            grid[i][j]=(n+x,y or first)
    return grid
def decode(b,c,j,i):
    wc=A.item(b,c,j,i)
    return dict(corner=c,drive=describe(GRID[j]),sample=wc._asdict(),label=status(wc))
def scan(m,b):
    sz=len(GRID);cnt=[Counter() for _ in NAMES];err=[Counter()for _ in NAMES]
    early=[{}for _ in NAMES];flares=[{}for _ in NAMES];slack=[Counter()for _ in NAMES]
    patterns=Counter()
    freq=len(G.SKEW)*4
    for c,corner in enumerate(C):
        jobs={k:[Counter() for j in NAMES]for k in ('gridA','gridB')}
        base=c*sz*30*ST.size
        for row,u in enumerate(GRID):
            w,d,s,v=u
            current=jobs['gridA'if row<sz//2 else 'gridB']
            last=((len(W)-1)*len(D)+D.index(d))*freq+row%freq
            stable=(row//(len(D)*freq))*(len(D)*freq)+row%freq
            for i in NAMES:
                idx=base+(row*30+i)*ST.size
                z=A.Core(*ST.unpack_from(b,idx))
                bad=bool(z.bad or z.warnings);ans=status(z)
                t=current[i];t['bad']+=z.bad;t['bad_or_warning']+=int(bad);t['unknown']+=int(bool(z.unknown))
                t['violating_rows']+=int(bool(z.warnings));t['violations']+=z.warnings
                cnt[i][ans]+=1
                if bad:
                    err[i][w,d]+=1;early[i].setdefault((w,d),(c,row))
                if i not in A.M.COMMON or w==W[-1]or d==-1:continue
                h=A.item(b,c,stable,i);r=A.item(b,c,last,i)
                if h.bad or h.warnings:continue
                if bad and not(r.bad or r.warnings):
                    k='joint_failure'
                elif not bad and (r.bad or r.warnings):
                    k='wide_failure'
                else:continue
                key=k+'_'+(ans if bad else status(r))
                slack[i][key]+=1
                # prefer a short skew and the smallest lag for presentation
                order=(abs(s),d,w,-s,v,c)
                if key not in flares[i]or order<tuple(flares[i][key]['order']):
                    flares[i][key]=dict(order=order,stable=decode(b,c,stable,i),wide=decode(b,c,last,i),joint=decode(b,c,row,i))
        for label,summaries in jobs.items():
            for i,r in enumerate(summaries):need(dict(r)==m['logs'][corner][label][i],corner,label,i,r)
    return cnt,err,early,slack,flares
def run(write=False):
    m,b=A.load()
    cnt,err,early,slack,flares=scan(m,b)
    cross=json.loads((E/'crossbench.json').read_bytes())
    limits=json.loads((E/'limits.json').read_bytes())
    variants={};price={}
    for i in NAMES:
        v=m['variants'][str(i)]
        grid=make_rect(err[i])
        z=variants[i]=dict(v,totals=cnt[i],fails=sum(err[i].values()),
                   stable_vs_late=slack[i],examples=flares[i],rows=[])
        z['nominal']=all(m['logs'][c]['nominal']['totals'][i][1]==0 and
                         not m['logs'][c]['nominal']['warnings'].get(str(i),0)for c in C)
        z['joint_class']=False
        if i in A.M.COMMON:
            active=cross[str(i)]
            z['fifo_failure']=active['bad']['fifo'];z['match_failure']=active['bad']['match1']
            previous=z['old_checks']
            z['joint_class']=not(z['fifo_failure']or previous['terminal']or previous['stream']or previous['stream_violations'])
            if z['joint_class']:z['fifo_fire']=max(limits[str(i)][c]['max_take']for c in C)
        for a,w in enumerate(W):
            safe=[D[j]for j,(n,reason)in enumerate(grid[a])if not n]
            upper=max(safe,default=None)
            witness=None
            if upper!=D[-1]:
                j=0 if upper is None else D.index(upper)+1
                reason=grid[a][j][1];c,row=early[i][reason]
                witness=decode(b,c,row,i)
                need(GRID[row][0]>=w and GRID[row][1]==D[j]and witness['label']!='1')
            z['rows'].append(dict(pulse=w,max_change=upper,first_failure=witness,
               bad=[n for n,q in grid[a]]))
        need(sum(cnt[i].values())==len(GRID)*4==108000)
    for title,eligible in [('pins',lambda v:True),('both',lambda v:v['joint_class']),
                         ('plus_replay',lambda v:v['joint_class']and not v['match_failure'])]:
        pick=price[title]=[]
        for q,w in enumerate(W):
            row=[]
            for j,d in enumerate(D):
                ok=sorted([i for i in NAMES if eligible(variants[i])and variants[i]['nominal']
                      and not variants[i]['rows'][q]['bad'][j]],key=lambda k:(Decimal(variants[k]['area']),k))
                winners=[i for i in ok if variants[i]['area']==variants[ok[0]]['area']]
                row.append(dict(valid=ok,min_area=winners))
            pick.append(row)
    out=dict(width=W,change=D,skew=G.SKEW,columns=variants,prices=price,
             rows_per_setting=len(C)*len(G.SKEW)*4)
    raw=R.pack(out)
    if write:F.write_bytes(raw)
    need(F.read_bytes()==raw)
    return out
def show(p):
    for k,r in p['columns'].items():
        if k not in A.M.COMMON:continue
        print(k,r['name'],r['area'],r['totals'],[b['max_change']for b in r['rows']],dict(r['stable_vs_late']))
    for title,g in p['prices'].items():
        print(title)
        last=None
        for w,z in zip(W,g):
            bands=[]
            for d,m in zip(D,z):
                v=m['min_area']
                if not bands or v!=bands[-1][1]:bands.append((d,v))
            if bands!=last:print('  ',w,bands)
            last=bands
if __name__=='__main__':show(run('--write'in sys.argv))
