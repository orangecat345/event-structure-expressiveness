"""Generate and seal a new finite test BEFORE calling VCS.
Targets three different questions. All stimuli have unequal widths, neither
from earlier unequal-width grids. One identical vector list at all corners.
"""
import sys,json,hashlib,lzma
from collections import Counter
from pathlib import Path
import dynamics as model, window as W
from readout import E,need,R
P=Path(__file__).resolve().parent
VECTORS=E/'planned.mem'
COMMIT=E/'sealed.json'
EXPECTED=E/'forecast.jsonl.xz'
N=4096
STRATA=['stable','thin','late']
class Stream:
    def __init__(self):self.a=12310983
    def draw(self,n):
        self.a=(1664525*self.a+1013904223)%(1<<32)
        return (self.a*n)>>32
    def choose(self,v):return v[self.draw(len(v))]
def generate(st):
    rnd=Stream();out=[];seen=set()
    for u in range(3):
        i=0
        while i<N:
            c=i%4;k=(i//4)%2
            p=st[c]
            x=rnd.draw(2);y=rnd.draw(2)
            if u==0:w=[501+rnd.draw(2200)for _ in range(2)]
            elif u==1:
                w=[50+rnd.draw(450)for _ in range(2)]
                if rnd.draw(2):w[rnd.draw(2)]=50+rnd.draw(39)
            else:
                w=[50+rnd.draw(2451)for _ in range(2)]
            if set(w)&{500,1000,2000}or w[0]==w[1]:continue
            # Edges just inside and outside the projected double window.
            mode=rnd.draw(6)
            if mode<=2:j=w[k]+rnd.choose(W.bounds(p,k))+rnd.draw(5)-2
            elif mode==3:
                # Race of an arrival with the enabling marker.
                j=p['wires'][k]['up']-p['wires'][1-k]['marker']+rnd.draw(5)-2
            elif mode==4:j=rnd.draw(3001)
            else:j=rnd.choose([0,1,2,w[k]-1,w[k],w[k]+1])
            skew=j if k==0 else -j
            dt=-1
            if u==2:
                q=model.evaluate(p,skew,*w,x)
                if q.wave and rnd.draw(5):
                    rise=rnd.choose(q.wave)[0]
                    lim=p['capture'][x]
                    dt=max(0,rise+rnd.choose([-lim['setup'],lim['hold']])+rnd.draw(5)-2)
                else:dt=rnd.draw(1201)
            t=(*w,skew,x,y,dt)
            if t in seen:continue
            seen.add(t);out.append(t);i+=1
    return out
def encode(t):
    a,b,s,x,y,d=t
    need(0<a<4096 and 0<b<4096 and abs(s)<32768 and -1<=d<65535)
    return f'{a:03X}{b:03X}{s+32768:04X}{d+1:04X}0{2*x+y:X}'
def decode(m):
    v=int(m,16)
    return v>>52,(v>>40)&4095,((v>>24)&65535)-32768,(v>>1)&1,v&1,((v>>8)&65535)-1
def planned():
    raw=VECTORS.read_text('ascii').splitlines()
    rows=list(map(decode,raw))
    need(len(rows)==len(set(rows))==N*3 and all(encode(t)==s for t,s in zip(rows,raw)))
    return rows
def build():
    st=W.load()['front'];rows=generate(st)
    inputs=(''.join(encode(t)+'\n'for t in rows)).encode()
    forecasts=bytearray();counts=[]
    for c,p in enumerate(st):
        hist=[Counter()for _ in STRATA]
        for n,(a,b,s,x,y,d)in enumerate(rows):
            res=model.evaluate(p,s,a,b,x,d)
            hist[n//N][res.label]+=1
            forecasts.extend((json.dumps([c,n+1,res.label,res.wave],separators=(',',':'))+'\n').encode())
        counts.append(hist)
    hashes={n:R.digest((P/n).read_bytes()) for n in ('blind.py','dynamics.py','window.py','blind.steps.sv','evidence/stages.json')}
    # All earlier *unequal* request pairs had widths from {500,1000,2000}.
    need(all(a!=b and not {a,b}&{500,1000,2000}for a,b,*_ in rows))
    certificate=dict(version=1,files=hashes,memory=R.digest(inputs),predictions=R.digest(forecasts),
        design='raw',strata=STRATA,per_stratum=N,corners=W.C,counts=counts,
        check='exact category, complete ordered notification intervals, and their conjunction. Count every difference.',
        priority=['? if unknown and timing warning','M if zero','2 if double','D if wrong','1 if clean'],
        selected='unequal widths; compare signal and data-edge boundaries; focus every 16th; same vectors at each corner')
    return inputs,forecasts,R.pack(certificate)
def run(write=False):
    v,b,c=build()
    for p,g in [(VECTORS,v),(COMMIT,c)]:
        if write and not p.exists():p.write_bytes(g)
        need(p.read_bytes()==g,p)
    if write and not EXPECTED.exists():EXPECTED.write_bytes(lzma.compress(b,preset=3))
    need(lzma.decompress(EXPECTED.read_bytes())==b)
    t=planned();need(len(t)==3*N)
    return R.digest(c),R.digest(b),json.loads(c)['counts']
if __name__=='__main__':print(run('--write'in sys.argv))
