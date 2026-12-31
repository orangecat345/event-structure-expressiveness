"""Offline textbook extracts. Every waveform shown is read from a parsed VCD.
Printed estimates and predicted cases are explicitly separate from replay.
"""
import json,sys,lzma
from pathlib import Path
import scope as S,window as W
from readout import E,R,P,need
BOOK=Path(__file__).resolve().parents[2]/'校订本'/'书稿'/'时差复验.json'
def read(name):return json.loads((E/(name+'.json')).read_bytes())
def summarize():
    pri=read('prices');window=W.load()
    d={}
    d['turns']={task:[[v['start'],v['end'],*[v['options'][n]['price']for n in (0,1,3)]]
                for v in x['feedback']]for task,x in pri['results'].items()}
    d['boundary']=[list(a)for k,a in sorted(pri['results']['fine']['steps'].items())]
    q=read('quotes')
    import cover
    rows=cover.load()
    def one(table,n):
        x=rows[table,0,n]
        need(x.skew>0 and x.x==0 and x.y==1 and x.late==0)
        return [table,n,x.skew,x.first,x.last,x.gap,x.pulse,x.answer]
    d['space']=[one('pin',v) for v in (898,2826)]
    d['cards']=[one('gap1',7087),one('pulse1',953),one('skew1',5343),one('skew1',5351)]
    v=q['columns']['3']
    d['split']=v['examples']['wide_failure_?']
    d['miss']=v['rows'][q['width'].index(181)]['first_failure']
    d['choice']=dict(w=q['width'],d=q['change'],n=q['rows_per_setting'],
      labels=[[q['columns'][str(i)]['name'],q['columns'][str(i)]['area'],
         q['columns'][str(i)].get('fifo_fire'),q['columns'][str(i)].get('old_checks',{}).get('margin')]
         for i in range(30)],tabs={k:[[e['valid']for e in row]for row in u]for k,u in q['prices'].items()})
    pin=read('pin')['logs'][S.C[0]]['waves']['0']['examples']
    d['pair']=[]
    for n in [141,143,3]:
        t=pin[str(n)]
        d['pair'].append(dict(n=n,change=t['edges']['x'],notify=t['edges']['notify'],capture=t['edges']['capture'],
                       answer=t['label'],start=t['x_start'],end=t['x_final']))
    front=S.load('front');back=S.load('back')
    points=[];settings=[]
    for c in range(4):
        w=[292,233,122,121][c]
        block=[]
        for j in range(-750,751):
            a=front[c,j,1];b=back[c,j,1]
            need(a.traces['inI']==b.traces['inI']and a.traces['inJ']==b.traces['inJ'])
            need(a.traces['Z']==front[c,j,0].traces['Z']and b.traces['Z']==back[c,j,0].traces['Z'])
            need(a.label==front[c,j,0].label and b.label==back[c,j,0].label)
            if b.label!='?':
                need(all([v for t,v in b.traces[q]]==['1','0']*int(b.label) for q in ('take','returned','outgoing')))
            def tx(v):return [t for t,n in v.traces['Z']]
            block.append([a.label,tx(a),b.label,tx(b),[t for t,v in b.traces['take']if v=='1']if b.label!='?'else[]])
        points.append(block)
        settings.append([w,[[r['up'],r['down'],r['rise'],r['fall']]for r in window['back'][c]['wires']],
                   window['back'][c]['minimum_low'],window['back'][c]['minimum_high']])
    d['samples']=points
    d['stages']=settings
    d['case']=read('eclipse')['case157']
    d['prediction']=read('score')['details']
    d['results']=read('score')['scores']['all']
    d['corners']=S.C
    return d
def make():
    d=summarize()
    return (json.dumps(d,ensure_ascii=False,separators=(',',':'),sort_keys=True)+'\n').encode()
if __name__=='__main__':
    b=make()
    if '--write'in sys.argv:BOOK.write_bytes(b)
    need(BOOK.read_bytes()==b)
    print(BOOK,len(b),R.digest(b))
