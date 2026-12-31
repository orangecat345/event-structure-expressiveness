"""Trial 09. Freeze boundary tests before the pin-platform simulation.
Never changes a previous seal or evidence set. Only raw is scored.
"""
import sys,json,lzma,hashlib
from pathlib import Path
from collections import Counter
from profiles import BASE,stages,need,profile,bounds
sys.path.insert(0,str(BASE.parent))
import blind as B, dynamics as D
from readout import R
E=BASE/'evidence'
MEM=E/'planned.mem'
SEAL=E/'sealed.json'
FCAST=E/'predicted.jsonl.xz'
JOBS={'inside':4096,'short':1024,'gap':1536,'late':1536,'local':4096}
def name(i):
    for k,v in JOBS.items():
        if i<v:return k
        i-=v
    raise ValueError(i)
def passbox(row):
    a,b,s,x,y,d=row
    return min(a,b)>=131 and abs(s)<=min(a,b)+40 and d<=max(79,239-abs(s))
def vectors():
    st=stages()['front']
    rows=[];seen=set()
    def add(row):
        if row in seen:return False
        need(B.decode(B.encode(row))==row)
        seen.add(row);rows.append(row)
        return True
    for t in [(131,131,171,0,0,79),(131,131,160,0,0,79),(131,131,0,0,0,239),
              (131,131,0,0,0,-1),(131,131,164,0,0,79),(131,131,-171,1,1,79)]:add(t)
    for j in range(172):
        for k in ((-1,1)if j else (1,)):
            for x in (0,1):
                for y in (0,1):
                    for d in (-1,max(79,239-j)):add((131,131,j*k,x,y,d))
    rng=B.Stream()
    while len(rows)<4096:
        w=131+rng.draw(3040)
        a,b=rng.choose([(w,w),(w,w+rng.draw(500)),(w+rng.draw(500),w)])
        j=rng.choose([w+40,160,161,0,rng.draw(w+41)])
        cap=max(79,239-j)
        add((a,b,j*rng.choose([-1,1]),rng.draw(2),rng.draw(2),rng.choose([cap,cap-1,-1,0,rng.draw(cap+1)])))
    # 1024 low-high-time failures, common witness slow/cold. Width 130
    # is the immediate boundary; include 129 as an internal control.
    for w in (130,129):
        for d in range(-1,240):
            for x in (0,1):
                for y in (0,1):
                    if len(rows)<5120:add((w,w,0,x,y,d))
    need(len(rows)==5120)
    for i in range(1536):
        w=131+i//4
        add((w,w,w+41,i%2,(i//2)%2,-1))
    need(len(rows)==6656)
    for i in range(1536):
        w=131+i//322
        j=(i//2)%161
        add((w,w,j,0,i%2,240-j))
    need(len(rows)==8192)
    # Probe both orientations at their own arcs. Test opposite late polarities.
    for c,p in enumerate(st):
        for e in range(2):
            count=0;v=profile(p,e);a,s,d,m,k,r,u,o,f,g,limit,H=v
            w,b,rt,ut,floor=bounds(v)
            while count<512:
                low=w+rng.choose([-1,0,0,1,2,3,10,rng.draw(900)])
                high=low+rng.choose([0,1,5,400,rng.draw(1000)])
                aa,bb=rng.choose([(low,high),(low,low),(high,low)])
                j=rng.choose([0,1,aa+b-1,aa+b,aa+b+1,a-k-1,a-k,a-k+1,low+b-1,low+b])
                x=rng.draw(2);y=rng.draw(2)
                cap=min(max(floor,rt-j),ut)-p['capture'][x]['setup']
                delta=rng.choose([-1,cap-1,cap,cap+1,cap+2,cap+25])
                count+=int(add((bb,aa,-j,x,y,delta)if e else(aa,bb,j,x,y,delta)))
    need(len(rows)==12288 and len(set(rows))==12288)
    need(all(passbox(t)for t in rows[:4096]))
    need(not any(passbox(t)for t in rows[4096:8192]))
    return rows
def build():
    rows=vectors();b=(''.join(B.encode(t)+'\n'for t in rows)).encode()
    forecast=bytearray()
    totals={}
    for c,p in enumerate(stages()['front']):
        counts=totals[c]={k:Counter()for k in JOBS}
        for n,(a,b0,s,x,y,d)in enumerate(rows):
            g=D.evaluate(p,s,a,b0,x,d)
            k=name(n);counts[k][g.label]+=1
            if passbox(rows[n]):need(g.label=='1',n,c)
            if c=={'short':0,'gap':3,'late':2}.get(k):need(g.label!='1',k,n,c)
            forecast.extend((json.dumps([c,n+1,g.label,g.wave],separators=(',',':'))+'\n').encode())
    paths=['Contracts.lean','Profiles.lean','profiles.py','frontier.py',
            '../dynamics.py','../window.py','../evidence/stages.json','../blind.steps.sv','../blind.py']
    info=dict(version=1,scope='raw pin platform, one cold pulse per input, preexisting four SDFs',
       conditions=['min(wI,wJ)>=131','abs(skew)<=min(wI,wJ)+40','change<=max(79,239-abs(skew))'],
       design='raw',groups=JOBS,score='five labels and ordered times of every notification. Keep all misses.',
       tests=['all inside rows pass every corner','short all fail c0','gap all fail c3','late all fail c2',
              'test remaining rows at each profile boundary'],
       corners=R.CORNERS,files={k:R.digest((BASE/k).read_bytes())for k in paths},memory=R.digest(b),
       predictions=R.digest(forecast),counts=totals)
    return b,R.pack(info),forecast
def run(write=False):
    b,t,r=build()
    if write:E.mkdir(exist_ok=True)
    for k,v in [(MEM,b),(SEAL,t)]:
        if write and not k.exists():k.write_bytes(v)
        need(k.read_bytes()==v,k)
    if write and not FCAST.exists():FCAST.write_bytes(lzma.compress(r))
    need(lzma.decompress(FCAST.read_bytes())==r)
    return dict(stimuli=R.digest(b),sealed=R.digest(t),predicted=R.digest(r))
if __name__=='__main__':print(run('--write'in sys.argv))
