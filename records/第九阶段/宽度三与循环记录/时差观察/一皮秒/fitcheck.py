"""Evaluate the executable rule without using any trial id as an input.
Mismatches are evidence and are not discarded. Repeated tests and changed
protocols are separately reported. See scopecheck.py for internal events.
"""
from collections import Counter,defaultdict,namedtuple
import sys,re,json,lzma
import window as W
from dynamics import evaluate
import readout as A
from readout import need,E,T,P,R
from window import C
import joint as J
from compare import outcome
LOCK=E/'estimate.json'
Trial=namedtuple('Trial','side job corner number s p0 p1 x y change label wave')
def intervals(a,h,b,k):
    return tuple((t,t+w)for t,w in [(a,h),(b,k)]if t>=0)
def convert(pin,job,p):
    d=p.offset if pin and p.mode==6 else -1
    return Trial('front'if pin else'back',job,C.index(p.corner),p.row,p.skew,p.width,p.width1,p.x,p.y,d,T.record(p).answer,
               intervals(p.lag,p.duration,p.lag2,p.duration2))
def tests(extra=True):
    for p in P.load():yield convert(True,'older_pin',p)
    for p in R.load():
        if p.design=='raw':yield convert(False,'older_fifo',p)
    for k in ['pin','fifo']:
        _,z=A.stored(k)
        for (job,c,design),rows in z.items():
            if design!='raw':continue
            for p in rows:yield convert(k=='pin',job,p)
    b=lzma.decompress(J.PIN.read_bytes())
    need(R.digest(b)==json.loads(J.META.read_bytes())['pin']['decoded_sha256'])
    for line in b.splitlines():
        if b'1",[0,'not in line:continue
        c,job,data=json.loads(line);p=J.Read(*data);need(not p.id)
        if job!='match1'and not extra:continue
        yield Trial('front',job,c,p.row,p.s,p.w0,p.w1,p.x,p.y,p.changed,outcome(p),intervals(p.lag,p.high,p.lag2,p.high2))
    if not extra:return
    import matrix as M
    from envelope import status
    _,b=M.load()
    for c in range(4):
        for j,(w,d,s,bits)in enumerate(M.GRID):
            p=M.item(b,c,j,0)
            yield Trial('front','grid',c,j+1,s,w,w,bits%2,bits//2,d,status(p),intervals(p.lag,p.high,p.lag2,p.high2))
def compare(trials):
    st=W.load();matrix=defaultdict(Counter);wf=defaultdict(Counter)
    examples={};doubles=Counter();hits=Counter();domains=Counter()
    for t in trials:
        p=st[t.side][t.corner]
        q=evaluate(p,t.s,t.p0,t.p1,t.x,t.change);name=t.job
        matrix[name][q.label+t.label]+=1
        if t.label!=q.label:examples.setdefault(name+' '+q.label+t.label,[list(t),list(q)])
        if q.wave!=t.wave:
            error='count'if len(q.wave)!=len(t.wave)else'leading'if q.wave and q.wave[0][0]!=t.wave[0][0]else'other'
            wf[name][error]+=1
            examples.setdefault(name+' '+error,[list(t),list(q)])
        else:wf[name]['exact']+=1
        if t.change<0 and min(t.p0,t.p1)>=[292,233,122,121][t.corner]:
            domains[name]+=1
            label=W.answer(p,t.s,t.p0,t.p1)
            if label!=t.label:examples.setdefault(name+' wide',[list(t),label])
            hits[name]+=int(label==t.label)
            doubles[name]+=int(t.label=='2')
    return dict(transitions=matrix,pulses=wf,counterexample=examples,analytic=dict(tested=domains,exact=hits,doubles=doubles))
def run(write=False):
    z=compare(tests())
    if write:LOCK.write_bytes(R.pack(z))
    need(LOCK.read_bytes()==R.pack(z))
    return z
if __name__=='__main__':
    z=run('--write'in sys.argv)
    for k,y in z['transitions'].items():print(k,dict(y),dict(z['pulses'][k]))
    print('closed formula',z['analytic'])
    for k,y in z['counterexample'].items():print(k,*y)
