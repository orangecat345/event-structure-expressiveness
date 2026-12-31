"""Score the predictions sealed before trial 08. Keep all disagreements."""
from collections import Counter,defaultdict
from bisect import bisect_left
from pathlib import Path
import json,sys,lzma,hashlib
import readout as A, margins as M, joint as J
from readout import E,R,P,need
import blind as B
import compare as V
from fitcheck import intervals
from matrix import check_wave
C=R.CORNERS
FOLDER=A.HERE/'blind_r8'
META=E/'newtests.json'
DATA=E/'newtests.jsonl.xz'
REPORT=E/'score.json'
def validate(k,p,stimulus):
    a,b,s,x,y,d=stimulus
    need((p.sg,p.w0,p.w1,p.x,p.y)==(s,a,b,x,y))
    need((p.mode,p.off)==((7,0)if d<0 else(6,d+abs(s))))
    need(p.last-p.start==abs(s))
def inspect(folder,selected):
    data=(folder/'wave.vcd').read_text('utf8')
    tr=A.tracebits(data,'pin',0)
    eq=0;alerts=0
    for p,v in selected:
        delta=p.sg;zero=p.last
        a=-max(0,delta);b=min(0,delta)
        end=zero+max(a+p.w0,b+p.w1,(p.off-abs(p.sg)))+37000
        prior={};edges={};after={}
        for k,w in tr.items():
            l=bisect_left(w,(p.start,''));r=bisect_left(w,(end,''))
            need(l>0)
            prior[k]=w[l-1][1];after[k]=w[r-1][1]
            edges[k]=[[t-zero,bit]for t,bit in w[l:r]]
        need(edges['d0']==[[a,'1'],[a+p.w0,'0']]and edges['d1']==[[b,'1'],[b+p.w1,'0']])
        need(prior['x']==str(p.x^(p.mode==6))and prior['y']==str(p.y))
        need(edges['x']==([[p.off-abs(p.sg),str(p.x)]]if p.mode==6 else[])and not edges['y'])
        aim=[[t,bit]for u,h in [(p.lag,p.width),(p.lag2,p.width2)]if u>=0 for t,bit in [(u,'1'),(u+h,'0')]]
        need(edges['notify']==aim,p.n,edges['notify'],aim)
        if not(p.unknown or v):
            need((after['capture']==str(p.x))==bool(p.samp))
            eq+=1
        else:alerts+=1
    return dict(rows=len(selected),known=eq,uncertain=alerts)
def source(write=False):
    meta=A.check_files('blind',FOLDER)
    seal,pre,hist=B.run()
    need(meta['changed']['sealed.json']==seal)
    need(meta['changed']['planned.mem']==R.digest(B.VECTORS.read_bytes()))
    meta['commit']=seal
    rows=B.planned();logs=meta['logs']={}
    b=bytearray()
    for c in ['rtl']+C:
        folder=FOLDER/c
        report=logs[c]=dict(exits=(folder/'exits.rpt').read_text().splitlines(),
                  compile_warnings=A.logsummary(folder/('compile.log'if c=='rtl'else 'annotate.log')))
        report['nominal']=A.parse(folder/'nominal.log','pin','nominal',c)[1]
        if c!='rtl':report['annotation']=A.annotation(folder,'pin')
        focus=[];repeat={}
        for j,step in [('new1',1),('focus1',16)]:
            file=folder/(j+'.log')
            with file.open('rb')as f:need((b'Doing SDF annotation ...... Done'in f.read(100000))==(c!='rtl'))
            n=Counter();bad=Counter();warning=Counter()
            for p,v in M.records(file,P.Full,len(rows)//step):
                n[p.id]+=1;bad[p.id]+=p.bad;warning[p.id]+=v
                idx=(p.n-1)*step
                validate(j,p,rows[idx])
                z=J.pinview(p,v)._replace(row=idx+1)
                if not idx%16:
                    if step==1:repeat[p.id,idx]=z
                    else:need(repeat.pop((p.id,idx))==z,c,p.id,idx)
                if p.id!=0 or c=='rtl':continue
                if j=='focus1':
                    focus.append((p,v));continue
                b.extend((json.dumps([C.index(c),list(z)],separators=(',',':'))+'\n').encode())
            report[j]=dict(n=n,bad=bad,warnings=warning)
        need(not repeat)
        if c!='rtl':report['vcd']=inspect(folder,focus)
    meta.update(columns=list(J.Read._fields),observations=4*len(rows),decoded_sha256=R.digest(b))
    if write:
        META.write_bytes(R.pack(meta));DATA.write_bytes(lzma.compress(b,preset=3))
    need(META.read_bytes()==R.pack(meta)and lzma.decompress(DATA.read_bytes())==b)
    return meta
def cases():
    v=B.planned();m=json.loads(META.read_bytes())
    doc=B.COMMIT.read_bytes()
    need(m['commit']==m['changed']['sealed.json']==R.digest(doc))
    b=lzma.decompress(DATA.read_bytes())
    forecasts=lzma.decompress(B.EXPECTED.read_bytes())
    need(R.digest(forecasts)==json.loads(doc)['predictions']and R.digest(b)==m['decoded_sha256'])
    need(m['columns']==list(J.Read._fields))
    lines=b.splitlines();prior=forecasts.splitlines()
    need(len(lines)==len(prior)==m['observations']==49152)
    for i,(s,before)in enumerate(zip(lines,prior)):
        c,j,expected,words=json.loads(before)
        u,l=json.loads(s);p=J.Read(*l);n=j-1
        need(i==c*len(v)+n and c==u and p.row==j and p.id==0)
        need((p.w0,p.w1,p.s,p.x,p.y,p.changed)==v[n])
        yield c,n,expected,tuple(map(tuple,words)),p
def evaluate(write=False):
    scores=defaultdict(Counter);detail=defaultdict(Counter)
    hist=Counter();errors=[]
    for c,n,expected,words,p in cases():
        actual=V.outcome(p)
        edge=intervals(p.lag,p.high,p.lag2,p.high2)
        good_wave=(words==edge and p.rises==p.falls==len(words))
        good_category=expected==actual
        k=B.STRATA[n//B.N]
        for group in ['all',k,f'{c}',f'{c} {k}']:
            a=scores[group];a['total']+=1;a['category']+=int(good_category)
            a['wave']+=int(good_wave);a['both']+=int(good_category and good_wave)
            a['warnings']+=p.warnings;a['unresolved']+=int(bool(p.unknown))
        detail[k][expected+actual]+=1
        hist[actual]+=1
        if not(good_category and good_wave):errors.append(dict(corner=c,index=n+1,
                 group=k,predicted=[expected,words],observed=actual,record=p._asdict()))
    z=dict(scores=scores,details=detail,answers=hist,errors=errors)
    if write:REPORT.write_bytes(R.pack(z))
    need(REPORT.read_bytes()==R.pack(z))
    return z
if __name__=='__main__':
    a=source('--write'in sys.argv);print(a['decoded_sha256'])
    d=evaluate('--write'in sys.argv)
    for k in ['all']+B.STRATA:print(k,dict(d['scores'][k]),dict(d['details'].get(k,{})))
    print('examples',d['errors'][:2])
