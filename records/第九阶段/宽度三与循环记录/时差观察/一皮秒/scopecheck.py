"""Stage-by-stage audit from the internal VCD projections."""
from collections import Counter
from itertools import product
import sys,json
import scope as S
from scope import need,C,R,E
import window as W
from dynamics import evaluate
DEST=E/'eclipse.json'
PULSES=[292,233,122,121]
def stage(p,w):
    t=w.traces
    u=PULSES[w.c]
    for a,b in [('inI','d0'),('inJ','d1')]if w.k=='front'else[('inI','req0'),('inJ','req1')]:
        need(t[a]==t[b] and w.inputs[a]==w.inputs[b]=='0')
    for i,g in enumerate(p['wires']):
        q=['I','J'][i];shift=[-max(w.s,0),min(w.s,0)][i]
        need(t['in'+q]==[[shift,'1'],[shift+u,'0']])
        need(t['trig'+q][0]==[shift+g['trigger'],'1'])
        need(t['flag'+q][0]==[shift+g['marker'],'1'])
        need(t['path'+q]==[[shift+g['up'],'1'],[shift+u+g['down'],'0']])
        if w.y==0:need(not t['bit'+q]and w.inputs['bit'+q]=='0')
    for x,y in [('pathI','A1'),('pathJ','A2'),('flagI','B'),('flagJ','C'),('Z','out'),('out','notify')]:
        need(w.inputs[x]==w.inputs[y]=='0'and t[x]==t[y])
    end=max(t[x][1][0]for x in ('A1','A2'))
    margin=min(t[x][1][0]for x in ('B','C'))-end
    need(margin>0)
    stamp=t['ret'][0][0]-t['notify'][-1][0]
    need(stamp>0)
    pred=evaluate(p,w.s,u,u,0)
    need(pred.label==W.answer(p,w.s,u,u)==w.label)
    need(t['Z']==[[a,v]for left,right in pred.wave for a,v in [(left,'1'),(right,'0')]])
    if w.k=='back'and w.label!='?':
        for x in ['take','outgoing','returned']:
            need([v for a,v in t[x]]==['1','0']*int(w.label))
    return margin,stamp
def run(write=False):
    model=W.load()
    z={k:S.load(k)for k in S.FOLDERS}
    evidence={};same=Counter()
    for k,a in z.items():
        data=evidence[k]={}
        for u,p in enumerate(model[k]):
            prices=Counter()
            low=[10**9,10**9];bands=[]
            for i in range(2):
                samples=[]
                for s in range(751):
                    x=a[u,(-1)**i*s,0]
                    samples.append(x.label)
                    y=a[x.c,x.s,1]
                    need(x.label==y.label and x.traces['Z']==y.traces['Z'])
                def section(target):
                    points=[j for j,v in enumerate(samples)if v in target]
                    need(points==list(range(min(points),max(points)+1)))
                    return [min(points),max(points)]
                tally=section('?2');ok=section('2')
                measured=tally[:1]+ok+tally[-1:]
                estimate=W.sample(p,i,PULSES[u])
                need(measured==estimate)
                bands.append(dict(measured=measured,from_arcs=estimate))
            for s,y in product(range(-750,751),range(2)):
                x=a[u,s,y]
                m=stage(p,x)
                low=[min(m[i],low[i])for i in (0,1)]
                prices[x.label]+=1
                if k=='front'and y==0:
                    b=z['back'][u,s,y]
                    need(all(x.traces[q]==b.traces[q]and x.inputs[q]==b.inputs[q] for q in ['inI','inJ','bitI','bitJ']))
                    same[x.label+b.label]+=1
            data[u]=dict(labels=prices,windows=bands,marker_retained_past_fall=low[0],
                       first_return_after_notify=low[1])
    main={k:{field:r.traces[field]for field in ['A1','A2','B','C','Z','ret']+
           (['take','outgoing','returned']if k=='back'else[])}for k,r in ((k,rows[2,157,0])for k,rows in z.items())}
    need(same['12']==16 and sum(same.values())==6004)
    d=dict(bench=evidence,zero_data=same,case157=main)
    if write:DEST.write_bytes(R.pack(d))
    need(DEST.read_bytes()==R.pack(d))
    return d
if __name__=='__main__':
    z=run('--write'in sys.argv)
    print(z['zero_data'])
    for k,v in z['case157'].items():print(k,v)
