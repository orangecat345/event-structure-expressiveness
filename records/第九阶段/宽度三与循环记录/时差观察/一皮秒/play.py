"""Replays and calculations on the 1 ps WaitMerge evidence.
corners 0=SS cold 1=SS hot 2=FF cold 3=FF hot. Times in integer ps,
skew J minus I. A code '?' is unresolved, never a pass.
"""
from pathlib import Path
from fractions import Fraction as F
from bisect import bisect_right
import argparse,json,sys,lzma,hashlib
from functools import lru_cache
import readout as A
from readout import R,T,E,need
import window,dynamics
def dataset(k):return json.loads((E/(k+'.json')).read_bytes())
def price(h=43,n=3,binary=False):
    if n<1 or n>1000 or not (0<=h<=96):raise ValueError('require 0<=h<=96, 1<=n<=1000')
    q=dataset('prices')['results']['binary'if binary else'fine']
    r,=[s for s in q['feedback']if s['start']<=h<=s['end']]
    out=[]
    for b in (0,1,2):
        opt=r['options'][(1<<b)-1]
        levels=opt['price']**n
        total=(levels-1).bit_length()+b
        items={}
        for grp in opt['groups']:
            a,=[t for t in q['prices'][grp]if t['start']<=h<=t['end']]
            items[grp]=a['cuts']
        out.append(dict(feedback_bits=b,cuts_by_corner_group=items,per_lane=opt['price'],
                   forward_symbols=levels,total_bits=total))
    return dict(lead=h,lanes=n,task='pass'if binary else 'five',fixed_length=out,
      best=min(v['total_bits']for v in out),condition='one common corner, exact prefix, advance sender knows d')
def menu(w=181,d=71,scope='both'):
    q=dataset('quotes')
    if w not in q['width'] or d not in q['change'] or scope not in q['prices']:
        raise ValueError('no interpolation; choose from '+str([q['width'],q['change'],list(q['prices'])]))
    i=q['width'].index(w);j=q['change'].index(d)
    live=q['prices'][scope][i][j]
    def label(k):
        r=q['columns'][str(k)]
        return [r['name'],r['area']]
    return dict(minimum_width=w,latest_data=d,scope=scope,
         tests_per_column=(len(q['width'])-i)*(j+1)*q['rows_per_setting'],
         top=list(map(label,live['min_area'])),all_valid=list(map(label,live['valid'])),
         condition='listed equal pulse widths, skews, changes, all four bit pairs and all four corners, cold reset')
def pair(c=2,s=157,y=0):
    if not -750<=s<=750 or c not in range(4)or y not in (0,1):raise ValueError('no matched capture for this input')
    import scope
    a,b=[scope.load(k)[c,s,y]for k in ('front','back')]
    result=dict(source='observed',corner=R.CORNERS[c],skew=s,word='0'+str(y))
    for n,r in zip(('front','back'),(a,b)):
        q=r.traces
        result[n]=dict(label=r.label,row=r.n,
            edges={k:q[k]for k in ('inI','inJ','bitI','bitJ','A1','A2','B','C','Z','ret','take','outgoing')if k in q})
    return result
@lru_cache(None)
def clocks():
    # R11 found the precise lower edge for writing each arrival marker.
    # Keep dynamics.py frozen: it is the kernel conditioned on BOTH writes.
    b=(E.parent/'准入'/'evidence'/'entry'/'clocks.json').read_bytes()
    need(hashlib.sha256(b).hexdigest()=='55b9a007748d2d0af9edf600288a2241cf5f2cc07986480337f587da33c271a9')
    return json.loads(b)
def model(p,side,c,s,i,j,x,d):
    g=clocks()[side][c]
    need(all(v['trigger']==g['up']for v in p['wires']))
    floor=max(g['up'],g['up']+g['high']-g['down'])
    saved=[w>=floor for w in (i,j)]
    answer=dynamics.evaluate(p,s,i,j,x,d)if all(saved)else dynamics.Decision('M',(),())
    return dict(marker_floor=floor,saved=saved,decision=answer._asdict())
def rule(side='front',c=2,s=157,i=122,j=122,x=0,d=-1):
    if side not in ('front','back') or c not in range(4)or x not in (0,1)or min(i,j)<=0 or d< -1:
        raise ValueError('invalid waveform')
    if side=='back'and d!=-1:raise ValueError('FIFO model has no variable data-edge rule')
    p=window.load()[side][c]
    a=model(p,side,c,s,i,j,x,d)
    out=dict(source='model only; not a VCS observation',side=side,corner=R.CORNERS[c],
              widths=[i,j],skew=s,final_x=x,change=d,**a)
    if min(i,j)>=T.REF[R.CORNERS[c]]and d==-1:
        out['two_then_clean_endpoints']=window.sample(p,int(s<0),j if s<0 else i)
    return out
def guard(ctx,measure,eps=F(0),kind='mixed',binary=False):
    import cover,splitbank,bankcheck as B
    from monitor import treemap
    if eps<0:raise ValueError('negative error')
    if eps>=F(1,2):
        return dict(status='impossible for this global task',collision=['late1','SS cold',559,560])
    tagged=len(ctx)==5
    task='binary'if binary else'fine'
    certfile=splitbank.FILE if tagged else cover.FILE
    cert,=[c for c in json.loads(lzma.decompress(certfile.read_bytes()))[task]['curves'][kind]
           if F(c['start'])<=eps<F(c['stop'])]
    allrows=splitbank.rows()if tagged else cover.load()
    rows={k:x for k,x in allrows.items()if x.context==ctx}
    ids=[k for k,x in rows.items()if all(abs(m-p)<=eps for m,p in zip(measure,B.coords(x)))]
    limit=4-binary-tagged
    out=dict(task=task,bench_known=tagged,kind=kind,price=cert['price'],worst=limit,
             eps=[cert['start'],cert['stop']],support=len(ids),examples=ids[:5])
    if not ids:
        return dict(out,status='outside promised measurement boxes')
    # A single decision tree works on the entire free context and error region.
    tab=B.decode(cert,B.compact(rows),task)[ctx]
    leaf=treemap(tab,limit)
    thresholds=B.tests(cert['bank'],ctx[0])
    steps=[]
    while isinstance(leaf,list):
        k,j,left,right=leaf
        t=thresholds[k][j]
        yes=measure[k]>=t
        steps.append([cover.AXES[k],str(measure[k]),'>='if yes else'<',str(t)])
        leaf=right if yes else left
    need({B.answer(rows[i],task)for i in ids}=={leaf}and len(steps)<=limit)
    return dict(out,status='supported',label=leaf,questions=steps,
                note='membership is checked separately; only comparisons under the promise are priced')
def row(which='skew1',c=2,n=3631):
    if c not in range(4):raise ValueError('invalid corner')
    import splitbank
    r=splitbank.rows().get((which,c,n))
    if not r:raise ValueError('no such projected row')
    return r._asdict()
def griditem(column=3,c=2,w=181,d=72,s=-128,word='00'):
    import matrix as M,envelope as Q
    if c not in range(4)or not 0<=column<30 or word not in ('00','01','10','11'):raise ValueError('unknown cell')
    t=(w,d,s,int(word[0])+2*int(word[1]))
    if t not in M.GRID:raise ValueError('not on the measured grid')
    m,b=M.load()
    return dict(name=m['variants'][str(column)]['name'],**Q.decode(b,c,M.GRID.index(t),column))
def selftest():
    need([price(h=43,n=3,binary=k)['best']for k in (False,True)]==[9,7])
    need([menu(d=i)['top']for i in (71,72,74,294,383)]==[[['set0d0','8.064']],[['sete0p2','11.466']],
          [['sete6p2','20.412']],[['phase','33.516']],[]])
    need(menu(d=72,scope='plus_replay')['top']==[])
    need(rule()['decision']['label']=='1' and rule('back')['decision']['label']=='2')
    need(griditem()['label']=='?')
    r=pair()
    need(r['front']['label']=='1'and r['back']['label']=='2')
    for k in (False,True):
        for j,expected in [(0,'1'),(1,'!'if k else'2')]:
            z=guard((R.CORNERS[2],1,0,1,j),[F('35.4'),F('121.6'),F(0)],F('.4'),'mixed',k)
            need(z['label']==expected and z['worst']==3-k)
    a=guard((R.CORNERS[0],1,0,1),[F(295),F(292),F(0)])
    need(a['label']=='1'and a['worst']==4)
    b=guard((R.CORNERS[0],1,0,1),[F(295),F(292),F(770)])
    need(not b['support'])
    for side,floors in [('front',(47,32,17,14)),('back',(52,32,17,15))]:
        for c,low in enumerate(floors):
            need(rule(side,c,0,low-1,131)['decision']['label']=='M')
            need(rule(side,c,0,low,131)['decision']['label']=='1')
    return 32
def main():
    p=argparse.ArgumentParser(description=__doc__)
    cmd=p.add_subparsers(dest='cmd',required=True)
    a=cmd.add_parser('advance');a.add_argument('h',type=int);a.add_argument('n',type=int);a.add_argument('--binary',action='store_true')
    a=cmd.add_parser('choose');a.add_argument('w',type=int);a.add_argument('d',type=int)
    a.add_argument('--scope',choices=['both','pins','plus_replay'],default='both')
    for name,keys in [('pair','c s y'),('model','side c s i j x d'),('row','which c n'),('grid','column c w d s word')]:
        a=cmd.add_parser(name)
        for k in keys.split():a.add_argument(k,type=str if len(k)>1 and k!='column' else int)
    a=cmd.add_parser('guard')
    a.add_argument('corner',type=int,choices=range(4))
    a.add_argument('order',type=int,choices=(-1,0,1));a.add_argument('word',choices=('00','01','10','11'))
    a.add_argument('measure',nargs=3,metavar='value',type=F,help='gap pulse late')
    a.add_argument('--eps',type=F,default=F(0))
    a.add_argument('--tag',choices=('pin','fifo'));a.add_argument('--kind',choices=('mixed','scaled','absolute'),default='mixed')
    a.add_argument('--binary',action='store_true')
    k=vars(p.parse_args());op=k.pop('cmd')
    if op=='guard':
        k['ctx']=(R.CORNERS[k.pop('corner')],k.pop('order'),*map(int,k.pop('word')))
        tag=k.pop('tag')
        if tag:k['ctx']+=(int(tag=='fifo'),)
    try:
        res=dict(advance=price,choose=menu,pair=pair,model=rule,row=row,guard=guard,grid=griditem)[op](**k)
    except ValueError as ex:p.error(str(ex))
    print(json.dumps(res,ensure_ascii=False,indent=1))
if __name__=='__main__':main()
