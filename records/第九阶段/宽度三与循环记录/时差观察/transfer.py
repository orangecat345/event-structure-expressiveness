"""Two testbenches of one raw netlist source. Finite-sample claims only.
CORNERS and measured widths are not interchangeable 'technology constants'.
"""
from fractions import Fraction as F
from collections import Counter,defaultdict,namedtuple
from itertools import combinations,product
from pathlib import Path
from bisect import bisect_right
import sys
import readings as fifo, pins
from meter import train,choose,gaps,need

Record=namedtuple('Record','bench corner row mode skew first last x y late context gap pulse answer')
REF=dict(zip(fifo.CORNERS,[292,233,122,121]))
SIMPLE=(F(1,3),F(3,8),F(3,4),F(1))
PRECISION=(F(5,16),F(8,21),F(3,4),F(137,138))
LABELS='1?2?1'
FILE=fifo.EVIDENCE/'gap.json'
def rate(g,w,t=SIMPLE):
    return LABELS[bisect_right(t,F(g,w))]
def record(p):
    if isinstance(p,pins.Pin):
        src='pin'
        need(bool(p.unknown)==bool(p.warnings)and p.rises==p.falls and not p.protocol)
        late=p.offset if p.mode==6 else 0
        if p.unknown:
            need(p.bad)
            label='?'
        elif not p.rises:
            need(p.mode==5 and p.bad)
            label='M'
        elif p.rises==2:
            need(p.toggles==2 and p.bad)
            label='2'
        elif p.bad:
            need(p.mode==6 and not p.sample and p.toggles==1 and p.rises==1)
            label='D'
        else:
            need(p.toggles==p.sample==p.rises==1)
            label='1'
    else:
        src='fifo';late=0
        need(p.design=='raw' and p.width==p.width1==REF[p.corner])
        label=fifo.cls(p)
    if not p.skew:
        a,b=p.width,p.width1
    elif p.skew>0:a,b=p.width,p.width1
    else:a,b=p.width1,p.width
    gap=max(0,abs(p.skew)-a)
    need(gap==max(0,p.skew-p.width,-p.skew-p.width1))
    ctx=(p.corner,(p.skew>0)-(p.skew<0),p.x,p.y)
    return Record(src,p.corner,p.row,p.mode,p.skew,a,b,p.x,p.y,late,ctx,gap,min(a,b),label)
def load():
    return [record(p)for p in fifo.load() if p.design=='raw']+[record(p)for p in pins.load()]
def tag(x):
    return x.bench,x.corner,x.row,x.mode,x.skew,x.first,x.last,x.x,x.y,x.late,x.gap,x.answer
def report(points):
    return dict(sorted(Counter(y.answer for y in points).items()))
def slim(t):
    return [str(x)for x in t]
def edges(p):
    return [(*slim((l,h)),k,a,b)for l,h,k,a,b in p]
def error(r,guess):
    return [v for v in r if guess(v)!=v.answer]
def counts(rows,fn):
    mistakes=error(rows,fn)
    return dict(rows=len(rows),wrong=len(mistakes),first=tag(mistakes[0])if mistakes else None,
             truth=report(rows),error_labels=report(mistakes))
def bands(rows):
    def worst(ts):
        limits=[]
        for j,t in enumerate(ts):
            discrepancies=[abs(t*REF[r.corner]-r.gap)for r in rows]
            limits.append(min(discrepancies))
        return limits
    for cuts in (SIMPLE,PRECISION):
        need(all(rate(x.gap,REF[x.corner],cuts)==x.answer for x in rows))
    need(worst(SIMPLE)==[F(8,3),F(3,2),F(31,4),F(6)])
    margin=worst(PRECISION)
    need(margin==[F(93,16),F(68,21),F(31,4),F(475,69)])
    # Each critical pair produces identical possible readings at the indicated
    # straight-line boundary in (gap error,reference error).
    constraints=[]
    for j,l,h in [(1,(108,292),(92,233)),(3,(283,292),(128,122))]:
        t=PRECISION[j];d=margin[j]
        need(l[0]+d==t*l[1]and h[0]-d==t*h[1])
        pair=[next(x for x in rows if x.gap==g and REF[x.corner]==w)for g,w in [l,h]]
        need(pair[0].answer!=pair[1].answer)
        constraints.append(dict(guard=str(t),bound=str(d),examples=list(map(tag,pair))))
    # First and third boundaries are redundant over all nonnegative errors.
    need(margin[0]>margin[1] and margin[2]>margin[3])
    return dict(simple=slim(SIMPLE),simple_slack=slim(worst(SIMPLE)),precise=slim(PRECISION),
             precise_slack=slim(margin),constraints=constraints)
def test():
    rows=load()
    F0=[x for x in rows if x.bench=='fifo']
    base=[x for x in F0 if x.mode==1]
    hold=[x for x in F0 if x.mode!=1]
    pin=[x for x in rows if x.bench=='pin' and x.mode<=3]
    unequal=[x for x in pin if x.mode==3]
    outside=[x for x in rows if x.bench=='pin' and x.mode>3]
    joint=F0+pin
    need(len(joint)==29288 and len(unequal)==2420 and all(x.first!=x.last for x in unequal))
    need(report(pin)=={'1':22814,'2':180,'?':150})
    need(report(joint)=={'1':28788,'2':284,'?':216})
    def absolute(group):
        return [(x.corner,x.gap,x.answer)for x in group]
    def norm(group):
        return [(None,F(x.gap,REF[x.corner]),x.answer)for x in group]
    bank,w,a,v,guess=train(absolute(base),'middle')
    need(slim(bank)==['41','175/2','118','359/2','225','591/2'])
    need(all(guess(x.corner,x.gap)==x.answer for x in joint))
    # A valid minimal calibration can also fail when transferred.
    bad=train(absolute(base))[-1]
    def score(fn,group=pin):return counts(group,lambda x:fn(x.corner,x.gap))
    need(score(bad)['wrong']==90)
    backwards=score(train(absolute(pin),'middle')[-1],F0)
    need(backwards['wrong']==36)
    def swap(fn):return counts(unequal,lambda x:guess(x.corner,max(0,abs(x.skew)-fn(x))))
    alt={k:swap(fn)for k,fn in [('first',lambda x:x.first),('later',lambda x:x.last),
        ('min',lambda x:min(x.first,x.last)),('max',lambda x:max(x.first,x.last)),
        ('average',lambda x:F(x.first+x.last,2))]}
    need([a['wrong']for a in alt.values()]==[0,132,66,66,132])
    # Exact 4-guard scale rule from the R06 grid. Nominal FIFO width
    # per corner is supplied independently of the pulse currently being tested.
    exact=train(norm(base))
    need(len(exact[0])==4 and exact[3][None]==list(LABELS))
    mid=train(norm(base),'middle')
    need(not error(hold+pin,lambda r:rate(r.gap,REF[r.corner])))
    leave={}
    for c in fifo.CORNERS:
        g=train(norm([x for x in base if x.corner!=c]),'middle')[-1]
        leave[c]=counts([x for x in F0 if x.corner==c],lambda x:g(None,F(x.gap,REF[x.corner])))
    need([f['wrong']for f in leave.values()]==[10,8,0,0])
    a1,w1,l1,v1,f1=train(absolute(joint))
    need(a1==[50,92,128,192,233,300])
    gaps1=gaps(absolute(joint))[1]
    sizes=[]
    for twice in range(18):
        try:num=len(choose(gaps1,twice)[0])
        except ValueError:num=None
        sizes.append(num)
    need(sizes==[6]*9+[7]*7+[8,None])
    norm2=train(norm(joint))
    need(len(norm2[0])==4 and norm2[3][None]==list(LABELS))
    wrong_formula=lambda r:rate(r.gap,r.first)
    invalid=[next(x for x in pin if x.corner==fifo.CORNERS[0]and x.row==n)for n in (746,2618,4434)]
    need(len({(x.context,F(x.skew,x.first))for x in invalid})==1 and [x.answer for x in invalid]==['2','1','1'])
    raw_skew=[next(t for t in pin if t.corner==fifo.CORNERS[0] and t.mode==1 and t.first==w and t.skew==1200 and t.x==0 and t.y==1)for w in (500,1000)]
    need({x.answer for x in raw_skew}=={'1','2'})
    return dict(totals=report(joint),cross=report(pin),grid=report(base),other=report(hold),
      gap_points=slim(bank),active={k:slim(u)for k,u in a.items()},labels=v,
      right_endpoint=score(bad),reverse=backwards,late_width=alt,
      joint_gap_witness=edges(w1),cost_per_halfps=sizes,
      ratio_witness=edges(norm2[1]),calibration_ratio=edges(exact[1]),scaled=bands(joint),
      normalized_midpoints=counts(hold+pin,lambda x:mid[-1](None,F(x.gap,REF[x.corner]))),
      no_width=counts(pin,wrong_formula),no_width_example=list(map(tag,invalid)),
      skew_example=list(map(tag,raw_skew)),held_corner=leave,
      misses_outside={k:counts([x for x in outside if x.mode==k],lambda x:rate(x.gap,REF[x.corner]))for k in (5,6)})
def run(write=False):
    d=test()
    if write:FILE.write_bytes(fifo.pack(d))
    need(FILE.read_bytes()==fifo.pack(d))
    return d
if __name__=='__main__':
    v=run('--write'in sys.argv)
    for k in ('totals','active','normalized_midpoints','no_width','misses_outside'):print(k,v[k])
