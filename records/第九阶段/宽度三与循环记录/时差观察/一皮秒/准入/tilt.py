"""Prospective experiment 10. Independent width minima, directional skew,
one-change cap, and the distinction between a point and its uncertainty set.
The seed, gate, raw classifier, all profiles, all inputs and expected outputs
are sealed before testing. One reset per vector, common list across corners.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,json,lzma
from profiles import BASE,stages,need
import frontier
from frontier import R,B,D
E=BASE/'evidence'/'tilt'
MEM=E/'planned.mem'
SEAL=E/'sealed.json'
FCAST=E/'predicted.jsonl.xz'
JOBS=('ties','admit','split','setup')

def latest(u,v):
    return min(max(79,239-u),max(80,240-v))
def wide(x,y,u):
    return y>=131 or x>=132 or (x>=131 and u==0)
def accepted(x,y,u,v,d):
    need(x>=76 and y>=76 and min(u,v,d)>=0)
    return wide(x,y,u) and u<=x+40 and v<=y+41 and d<=latest(u,v)
def inside(row):
    x,y,s,_,_,d=row
    return accepted(x,y,max(s,0),max(-s,0),max(d,0))
def plans():
    out=[]
    def add(x,y,s,d):
        out.extend((x,y,s,b,c,d)for b,c in product(range(2),repeat=2))
    for x,y in product((76,81,82,128,129,130,131,132),repeat=2):
        for s in (-12,-4,-3,-2,-1,0,1,2,3,4,12,13):add(x,y,s,-1)
    need(len(out)==3072)
    for k in range(32):
        x,y=((132+k,76+k)if k<16 else (60+k,115+k))
        for side in range(2):
            sign=(-1)**side
            e=x+40 if not side else y+41
            for j in [1,2,3,7,11,19,e//2,e-8,e-3,e-2,e-1,e]:
                add(x,y,j*sign,latest(j,0)if not side else latest(0,j))
    need(len(out)==6144)
    for k in range(96):
        x,y=((76+k,200+k)if k<48 else(152+k,28+k))
        for s in (x+41,-(y+42)):
            for d in (-1,0,20,45):add(x,y,s,d)
    need(len(out)==9216)
    for k in range(32):
        x,y=(124+k,173+k)if k<16 else(176+k,108+k)
        for s in (0,1,10,84,159,160,-1,-2,-20,-158,-159,-160):
            cap=latest(max(s,0),max(-s,0))
            for d in (cap,cap+1):add(x,y,s,d)
    need(len(out)==len(set(out))==12288)
    return out

def group(i):return JOBS[i//3072]

def generate():
    plans0=plans()
    b=''.join(B.encode(t)+'\n'for t in plans0).encode()
    pred=bytearray()
    counts=[{k:Counter()for k in JOBS}for _ in range(4)]
    for c,p in enumerate(stages()['front']):
        for i,r in enumerate(plans0):
            x,y,s,i0,i1,d=r
            h=D.evaluate(p,s,x,y,i0,d)
            name=group(i)
            counts[c][name][h.label]+=1
            pred.extend((json.dumps([c,i+1,h.label,h.wave],separators=(',',':'))+'\n').encode())
            if inside(r):need(h.label=='1',r,c,h)
            if name=='admit':need(inside(r))
            if name=='split'and c==3:need(h.label!='1'and len(h.wave)==2)
            if name=='setup'and c==2 and not i0:need((h.label=='1')==inside(r))
    paths=['Contracts.lean','Profiles.lean','Directed.lean','profiles.py','tilt.py',
           '../dynamics.py','../window.py','../evidence/stages.json','../blind.steps.sv','../blind.py']
    info=dict(version=1,design='raw',scope='pin platform only. Integer ps. One cold transaction per stimulus.',
         assumptions=['X,Y>=76','I may lead by U, J may lead by V, including simultaneous arrival',
                      'one change on I no later than D or stable'],
         criterion=['Y>=131 or X>=132 or (X>=131 and U==0)','U<=X+40','V<=Y+41',
                    'D<=min(max(79,239-U),max(80,240-V))'],
         groups={k:3072 for k in JOBS},
         goals=['Compare exact labels and all notification segments. Report all differences.',
           'For any row whose full directed box qualifies: pass on every corner.',
           'At c0 stable 131/130 passes at 0 and fails at I leading by 1.',
           'Every split stimulus: c3 fails with two segments.',
           'Setup section: c2 with final I=0 passes at cap and fails at cap+1.'],
         files={f:R.digest((BASE/f).read_bytes()) for f in paths},corners=R.CORNERS,
         memory=R.digest(b),predictions=R.digest(pred),counts=counts)
    return b,R.pack(info),pred

def run(write=False):
    b,z,p=generate()
    if write:E.mkdir(parents=True,exist_ok=True)
    for path,t in [(MEM,b),(SEAL,z)]:
        if write and not path.exists():path.write_bytes(t)
        need(path.read_bytes()==t)
    if write and not FCAST.exists():FCAST.write_bytes(lzma.compress(p))
    need(lzma.decompress(FCAST.read_bytes())==p)
    return dict(stimuli=R.digest(b),sealed=R.digest(z),predicted=R.digest(p))
if __name__=='__main__':print(run('--write'in sys.argv))
