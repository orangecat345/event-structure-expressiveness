"""Signed double-notification and clean-reception windows, in picoseconds.
The analysis inputs are path sums, receiver requirements and single-stage
latencies taken from *existing* annotated files. No fitted skew or label.
"""
from decimal import Decimal
from pathlib import Path
from collections import Counter,defaultdict
import json,re,sys
from itertools import product
import readout as A
from readout import T,P,R,E,need
C=R.CORNERS
LOCK=E/'stages.json'
SIDES={'front':P.PINS,'back':R.ROOT}
def parameters(k,u):
    folder=SIDES[k]
    pin=k=='front'
    f=folder/C[u]/'corner.sdf'
    b=f.read_bytes()
    s=b.decode('utf8')
    need(re.search(r'\(TIMESCALE\s+1\s*ns\)',s)and C[u]+'_ccs'in s)
    gate=1 if pin else 2
    def integer(word,signed=False):
        values=word.split('::')
        need(len(values)==2)
        x=Decimal(values[u<2])*1000
        need(int(x)==x and (signed or x>=0))
        return int(x)
    blocks={}
    for item in s.split('(CELL\n')[1:]:
        inst=re.search(r'\(INSTANCE ([^)]*)\)',item)
        if not inst:continue
        name=inst[1];blocks[name]=item
    zeros=[p for p in s.splitlines()if '(INTERCONNECT 'in p and 'core_0/'in p]
    need(len(zeros)>20 and all('(0.000::0.000)'in a for a in zeros))
    def io(inst,src,dst='Z',condition=''):
        pat=(re.escape(condition)+r'\s+' if condition else '')+re.escape('(IOPATH '+src+' '+dst)+r'\s+\(([^)]+)\)\s+\(([^)]+)\)'
        n,=re.findall(pat,blocks[inst])
        return [integer(t)for t in n]
    ends=['sink_0','par_0/ffState']if pin else['down_0/sender/ffState/u']
    def threshold(t):
        limits=[integer(re.findall(r'\(WIDTH \('+t+r' CK\) \(([^)]+)\)\)',blocks[n])[0])for n in ends]
        return max(limits)
    capture=[]
    if pin:
        for sense in ['negedge','posedge']:
            su,ho=[integer(re.findall(r'\('+what+r' \('+sense+r' D\)\s+\(COND ENABLE_RDN==1\'b1\s+\(posedge CK\)\) \(([^)]+)\)\)',blocks['sink_0'])[0],True)for what in ('SETUP','HOLD')]
            need(su+ho>1)
            capture.append(dict(setup=su,hold=ho))
    wires=[]
    for e in range(2):
        gatepath='core_0/U'+str(gate)
        path=[]
        for i,j in product(range(1,4),range(1,3)):
            pos=f'core_0/outdelay{e}/delay{i}/delay{j}/'
            path.extend([io(pos+'d','I'),io(pos+'g','A1')])
        # The marker path follows the incoming request, before common release.
        trigger=io(f'core_0/U{gate+2-e}','A1')
        mark=io('core_0/'+['firstTap','secondTap'][e]+'/ffState','(posedge CK)','Q')
        rise,fall=io(gatepath,'A'+str(1+e))
        cond=f"(COND A1==1'b{1-e}&&A2==1'b{e}"
        open_gate=io(gatepath,['C','B'][e],condition=cond)[0]
        # Least external width which allows every transition on a single
        # delay path in the pending-transition model (equality is accepted).
        ra=fa=bound=0
        for a,d in path:
            bound=max(bound,ra+a-fa);ra+=a;fa+=d
        wires.append(dict(up=ra,down=fa,minimum=bound,trigger=trigger[0],marker=mark[0]+trigger[0],
                          rise=rise,fall=fall,opening=open_gate))
    return dict(sha256=R.digest(b),zero_interconnects=len(zeros),wires=wires,capture=capture,
            minimum_high=threshold('posedge'),minimum_low=threshold('negedge'))
def extract(write=False):
    z={k:[parameters(k,u)for u in range(4)]for k in SIDES}
    if write:LOCK.write_bytes(R.pack(z))
    need(LOCK.read_bytes()==R.pack(z))
    return z
def bounds(p,e):
    """Thresholds in signed gap j - early_width. They can be negative."""
    t=p['wires'][e];v=p['wires'][1-e]
    h=p['minimum_high'];l=p['minimum_low']
    a=t['down']-v['up']+t['fall']
    b=t['down']-v['marker']-t['opening']
    return [a,a+max(0,l-v['rise']),b-max(0,h-t['fall']),b]
def answer(p,skew,w0,w1):
    e=int(skew<0);z=abs(skew)-(w0,w1)[e]
    a,f,g,b=bounds(p,e)
    if z<a or z>b:return '1'
    return '2'if f<=z<=g else'?'
def sample(p,e,w):
    return [z+w for z in bounds(p,e)]
def load():return json.loads(LOCK.read_bytes())
if __name__=='__main__':
    z=extract('--write'in sys.argv)
    for k,li in z.items():
        for u,p in enumerate(li):
            print(k,u,*[sample(p,e,[292,233,122,121][u])for e in (0,1)],p['minimum_high'],p['minimum_low'],
                [t['marker']for t in p['wires']])
