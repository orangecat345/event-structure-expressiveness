"""The matched projection. Verify the entire zero-error obstruction and
the reuse of one existing advance letter without relying on interpolation.
Only raw match1 is added. The independent late and width stresses are not.
"""
import sys,json,lzma
from itertools import combinations
from collections import defaultdict,Counter
from bisect import bisect_right
import joint as J
import checktime as K
from joint import C,E,need,R
from compare import outcome,bad,dirty
from prefixcheck import Trace,prefix
FILE=E/'context.json'
def newrows():
    b=lzma.decompress(J.PIN.read_bytes())
    need(R.digest(b)==json.loads(J.META.read_bytes())['pin']['decoded_sha256'])
    for line in b.splitlines():
        if b'"match1",[0,'not in line:continue
        c,job,t=json.loads(line)
        z=J.Read(*t);need(job=='match1'and z.id==0 and z.changed==-1)
        need(z.w0==z.w1==[292,233,122,121][c])
        need((z.s,z.x,z.y)==J.identifier(z.row))
        a=-max(z.s,0);b=min(z.s,0)
        history=sorted([(a,'I+'),(a+z.w0,'I-'),(b,'J+'),(b+z.w1,'J-')])
        frozen=tuple(x for x in history if x[0]<=0)
        after=tuple(x for x in history if x[0]>0)
        y=outcome(z)
        need(y in ('1','2','?')and z.lag>=96)
        yield Trace(c,job,z.row,((c,z.x,z.y),frozen),after,z.lag,z.x,0,y)
def fifo(x):return x.bench in ('fifo','skew1')
def describe(r):return (r.bench,r.corner,r.row,r.change,r.limit,r.answer)
def compare(rows):
    groups=defaultdict(list);pairs=Counter();bins=Counter();cross=Counter();corner=defaultdict(Counter)
    for x in rows:groups[x.head].append(x)
    for g in groups.values():
        tests=[x for x in g if x.bench=='match1']
        orig=[x for x in g if x.bench!='match1']
        # Among the new rows, the corner, order of rises and initial bits
        # already determine the input. All GES sets use the same origin.
        need(len(tests)<=1)
        for x in tests:
            for y in orig:
                pairs[y.bench]+=1
                if x.events==y.events:
                    if y.bench=='skew1':
                        need(x.row==y.row)
                        bins[x.answer+y.answer]+=1
                    else:
                        pairs['same input repeated in '+y.bench]+=1
                        need(x.answer==y.answer,x,y)
                if x.answer==y.answer:continue
                left=min(x.limit,y.limit)-96
                if prefix(x,left)==prefix(y,left):
                    need(fifo(y)and x.row==y.row and y.bench=='skew1')
                    need(x.events==y.events and x.change==y.change==0)
                    cross[x.answer+y.answer]+=1
                    corner[x.corner][x.answer+y.answer]+=1
        # Also check that the old FIFO conflicts with no old pin inputs
        # when reassigning it to ANY token other than the first one.
        loops=[x for x in orig if fifo(x)]
        old=[x for x in orig if not fifo(x)]
        for x,y in combinations(loops,2):
            pairs['two FIFO records']+=1
            if x.answer!=y.answer:need(prefix(x,min(x.limit,y.limit)-96)!=prefix(y,min(x.limit,y.limit)-96),x,y)
        for x in loops:
            need(x.change==0)
            for y in old:
                pairs['older across benches']+=1
                if x.answer!=y.answer:
                    need(prefix(x,min(x.limit,y.limit)-96)!=prefix(y,min(x.limit,y.limit)-96),x,y)
    need(len(rows)==169256 and sum(bins.values())==24016)
    need(sum(cross.values())==448 and cross['12']==64)
    need(dict(bins)==json.loads((E/'crossbench.json').read_bytes())['0']['transitions'])
    calibration={}
    for u in range(4):
        # A 0--1200 edge exists separately in EVERY corner even at h=0.
        idx={x.row:x for x in rows if x.bench=='late1'and x.corner==u}
        x=idx[1];y=idx[4807]
        need(x.change==0 and y.change==1200 and x.limit==y.limit<1200)
        need(prefix(x,x.limit)==prefix(y,y.limit)and x.answer=='1' and y.answer=='D',x,y)
        need(corner[u]['1?']+corner[u]['?1']+corner[u]['12']>0)
        calibration[u]=[describe(x),describe(y)]
    return dict(compared=pairs,identical=bins,blocked=cross,by_corner=corner,calibration=calibration)
def audit(rows):
    cert=json.loads((E/'prices.json').read_bytes())
    result={}
    for task,model in cert['results'].items():
        def answer(x):return x.answer if task=='fine' or x.answer=='1'else'!'
        table=model['prices']
        bycorner=K.demanding(rows,answer)
        audits=regions=0
        for key,segments in table.items():
            for plan in segments:
                cut=plan['cuts']
                need(0<cut[0]<=1200 and len(cut)==plan['price']-1)
                # Map the extra FIFO vertex to the old symbol at d = 1200,
                # which is always a neighbour of d = 0.
                def token(x):
                    return bisect_right(cut,1200 if fifo(x)else x.change)
                for c in map(int,key):
                    for block in bycorner[c]:
                        K.testword(block,answer,plan['end'],token)
                        audits+=len(block)
                regions+=1
        result[task]=dict(checked_regions=regions,checked_mixed=audits,
                extremes={k:[z[0]['price'],z[-1]['price']]for k,z in table.items()})
    return result
def run(write=False):
    h=K.readrows()+list(newrows())
    need(len(h)==169256)
    d=compare(h)
    d['checks']=audit(h)
    d['observations']=len(h)
    if write:FILE.write_bytes(R.pack(d))
    need(FILE.read_bytes()==R.pack(d))
    return d
if __name__=='__main__':print(run('--write'in sys.argv))
