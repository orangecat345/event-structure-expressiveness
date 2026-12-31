"""Clocking the two retained markers. Numeric projection only.
--extract is private: R04/R06 SDF input files required. No cell models copied.
--write seals the 11th stimulus and forecast. No command invokes the simulator.
"""
from collections import Counter
from decimal import Decimal
from itertools import product
from pathlib import Path
import sys,json,re,lzma
from profiles import BASE,need,stages
from tilt import R,B,D,latest
import window as W
E=BASE/'evidence'/'entry'
GATES=E/'clocks.json'
MEM=E/'planned.mem'
SEAL=E/'sealed.json'
FCAST=E/'predicted.jsonl.xz'

def extract(write=False):
    out={}
    for k,v in stages().items():
        out[k]=[]
        for c,p in enumerate(v):
            raw=(W.SIDES[k]/R.CORNERS[c]/'corner.sdf').read_bytes()
            need(R.digest(raw)==p['sha256'])
            s=raw.decode()
            def field(t):
                a,b=t.split('::')
                q=Decimal(b if c<2 else a)*1000
                need(q==int(q)and q>=0)
                return int(q)
            def block(name):return s.split('(INSTANCE '+name+')',1)[1].split('(CELLTYPE',1)[0]
            clocks=[]
            for i,name in enumerate(['firstTap','secondTap']):
                tap='core_0/'+name+'/ffState'
                wire='core_0/U'+str((3 if k=='front'else 4)-i)
                need('(INTERCONNECT '+wire+'/Z '+tap+'/CK (0.000::0.000))' in s)
                t,=re.findall(r'\(IOPATH A1 Z \(([^)]+)\) \(([^)]+)\)',block(wire))
                up,down=map(field,t)
                m,=re.findall(r'\(WIDTH \(posedge CK\) \(([^)]+)\)\)',block(tap))
                high=field(m)
                need(p['wires'][i]['trigger']==up and high<=down)
                clocks.append(dict(up=up,down=down,high=high))
            need(clocks[0]==clocks[1])
            out[k].append(clocks[0])
    b=R.pack(out)
    if write:
        E.mkdir(exist_ok=True,parents=True)
        if not GATES.exists():GATES.write_bytes(b)
    need(GATES.read_bytes()==b)
    return out
def gates():
    g=json.loads(GATES.read_bytes())
    for k,v in stages().items():
        for c,p in enumerate(v):
            m=g[k][c]
            need(m['down']>=m['high']>0 and p['wires'][0]['trigger']==p['wires'][1]['trigger']==m['up'])
    return g

def write_ok(m,w):
    # The pending trigger transition must survive AND be high long enough.
    return m['up']<=w and m['up']+m['high']<=w+m['down']
def model(p,g,x,y,s,b,c,d):
    if not (write_ok(g,x) and write_ok(g,y)):return D.Decision('M',(),())
    return D.evaluate(p,s,x,y,b,d)

def rule(mode,x,y,u,v,d):
    need(mode in ('pins','closed','both') and x>0 and y>0 and min(u,v,d)>=0)
    a,b=(47,76)if mode=='pins'else(52,82)
    j=40 if mode=='pins'else 33
    return (min(x,y)>=a and (y>=131 or x>=132 or (x>=131 and u==0 and y>=b))
       and u<=x+j and v<=y+j+1 and(mode=='closed'or d<=latest(u,v)))

def admitted(r):
    x,y,s,b,c,d=r
    return rule('pins',x,y,max(s,0),max(-s,0),max(d,0))
def plans():
    rows=[]
    for w,side,other in product(range(1,97),range(2),(130,131,132,151)):
        x,y=(other,w)if side else(w,other)
        pos=x+40;neg=y+41
        points=[(0,-1),(1,-1),(-1,-1),(pos,-1),(pos+1,-1),(-neg,-1),(-neg-1,-1),
            (0,239),(0,240),(pos,latest(pos,0)),(pos,latest(pos,0)+1),
            (-neg,latest(0,neg)),(-neg,latest(0,neg)+1),(x+41,0),(-y-42,0),(0,0)]
        for m,(s,d) in enumerate(points):
            rows.append((x,y,s,m%2,m//2%2,d))
    need(len(rows)==len(set(rows))==12288)
    return rows

def generate():
    rows=plans()
    b=''.join(B.encode(t)+'\n'for t in rows).encode()
    pred=bytearray()
    counts={}
    for c,(p,g)in enumerate(zip(stages()['front'],gates()['front'])):
        hist=counts[c]=Counter()
        for i,r in enumerate(rows):
            h=model(p,g,*r)
            hist[h.label]+=1
            if admitted(r):need(h.label=='1',c,r,h)
            pred.extend((json.dumps([c,i+1,h.label,h.wave],separators=(',',':'))+'\n').encode())
    paths=['Contracts.lean','Profiles.lean','Directed.lean','profiles.py','entry.py','evidence/entry/clocks.json',
           'tilt.py','../dynamics.py','../window.py','../evidence/stages.json','../blind.steps.sv','../blind.py']
    info=dict(version=1,scope='one cold pulse pair, front, raw, integer ps. All other inputs as in trials 08-10.',
         thresholds=[47,32,17,14],corners=R.CORNERS,assumptions=['the trigger OR has inertial delay',
            'both markers required','independent width minima X,Y, early I skew U and early J skew V'],
         criterion=['min(X,Y)>=47','Y>=131 or X>=132 or (X>=131 and U==0 and Y>=76)',
                    'U<=X+40 and V<=Y+41','D<=min(max(79,239-U),max(80,240-V))'],
         goal=['Predict every segment and label. Preserve every disagreement.',
            'Compare original model and gated model per same stimulus.',
            'At coincident requests, test the first rise of each trigger, flag and delayed pulse path in VCD.',
            'For every admitted envelope: expect every contained measurement to pass.'],
         files={f:R.digest((BASE/f).read_bytes()) for f in paths},
         counts=counts,memory=R.digest(b),predictions=R.digest(pred))
    need(info['thresholds']==[g['up']for g in gates()['front']])
    return b,R.pack(info),pred
def run(write=False):
    b,t,p=generate()
    for path,z in ((MEM,b),(SEAL,t)):
        if write and not path.exists():path.write_bytes(z)
        need(path.read_bytes()==z)
    if write and not FCAST.exists():FCAST.write_bytes(lzma.compress(p))
    need(lzma.decompress(FCAST.read_bytes())==p)
    return dict(stimuli=R.digest(b),sealed=R.digest(t),predicted=R.digest(p))
if __name__=='__main__':
    if '--extract'in sys.argv:print(extract('--write'in sys.argv))
    print(run('--write'in sys.argv))
