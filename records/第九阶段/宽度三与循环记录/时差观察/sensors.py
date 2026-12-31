"""Exact comparison banks for the union of both main campaigns and two
diagnostics. Sign, PVT corner and data bits are free. No bench/mode input."""
from collections import defaultdict,Counter
from itertools import combinations
from fractions import Fraction as F
from bisect import bisect_right
import sys
import transfer as T
from meter import train,need
FILE=T.fifo.EVIDENCE/'sensors.json'
AXES=('gap','pulse','late')
def result(row,binary=False):
    if binary:return '1' if row.answer=='1'else '!'
    return row.answer
def address(r,col):
    if col=='gap':return r.corner
    if col=='pulse':return (r.corner,r.context[1],r.x,r.y)
    return (r.corner,r.x,r.y)
def select(r,col):
    if col=='gap':return r.mode<=3
    return r.mode==(5 if col=='pulse'else 6)
def val(row,col,norm):
    x=getattr(row,col)
    return F(x,T.REF[row.corner]if norm else 1)
def hit(r,s,axes,scales):
    # Set of threshold intervals on which this pair has opposite answers.
    need(r.context==s.context and r.answer!=s.answer)
    out={}
    for j in axes:
        for bias in scales:
            a,b=sorted((val(r,j,bias),val(s,j,bias)))
            if b>a:out[j,bias]=(a,b)
    return out
def witness(rows,norm,binary):
    # Choose pairs with disjoint separating predicates. Only the +10 ns
    # narrow-pulse pair also changes the raw gap and is explicitly checked.
    pairs=[]
    for k in AXES:
        sub=[x for x in rows if select(x,k)and (k!='gap'or x.bench=='fifo')]
        if norm and k=='gap':sub=[x for x in sub if x.corner==T.fifo.CORNERS[0]]
        points=[(x.context,val(x,k,norm),result(x,binary))for x in sub]
        req=train(points)[1]
        lookup={(p[0],p[1]):r for p,r in zip(points,sub)}
        for a,b,g,y,z in req:
            x0,x1=lookup[g,a],lookup[g,b]
            need(y!=z and y==result(x0,binary)and z==result(x1,binary))
            cuts=hit(x0,x1,AXES,[False,True]if norm else [False])
            need(cuts)
            pairs.append((k,x0,x1,cuts))
    for (_,x1,y1,f),(_,x2,y2,g)in combinations(pairs,2):
        for q in f.keys()&g.keys():
            a,b=f[q];c,d=g[q]
            need(max(a,c)>=min(b,d),'overlap',q,f[q],g[q])
    return [(k,T.tag(p),T.tag(q))for k,p,q,f in pairs]
def bank(rows,norm,binary):
    by={}
    for k in AXES:
        raw=[x for x in rows if select(x,k)]
        labels=[(address(x,k),val(x,k,norm),result(x,binary))for x in raw]
        b,d,use,ans,f=train(labels)
        by[k]=b,use,ans
    return by
def decision(rows,norm=False,binary=False):
    by=bank(rows,norm,binary)
    pairs=witness(rows,norm,binary)
    counts=[len(by[k][0])for k in AXES]
    expected=([2,4,4]if norm else [5,5,7])if binary else([4,5,6]if norm else[6,6,12])
    need(counts==expected and sum(counts)==len(pairs))
    answers={};paths=Counter()
    rec={}
    for r in rows:
        # Every policy branch below uses only known context and responses
        # from a single common bank, never the testbench or the mode number.
        code=tuple(bisect_right(by[k][0],val(r,k,norm))for k in AXES)
        need(answers.setdefault((r.context,code),result(r,binary))==result(r,binary))
        num=0;asked=[]
        def tests(k):
            cuts=by[k][1].get(address(r,k),[])
            outcomes=by[k][2].get(address(r,k),['1'])
            return cuts,outcomes
        def query(k,j):
            nonlocal num
            num+=1
            threshold=tests(k)[0][j]
            need(threshold in by[k][0])
            answer=val(r,k,norm)>=threshold
            asked.append((k,str(threshold),int(answer)))
            return answer
        def read(k,lo,hi):
            # Inclusive range of the remaining constant runs.
            cuts,out=tests(k)
            if lo==hi:return out[lo]
            mid=(hi+lo)//2
            if query(k,mid):return read(k,mid+1,hi)
            return read(k,lo,mid)
        g,yg=tests('gap')
        p,yp=tests('pulse')
        d,yd=tests('late')
        need(yp[-1]=='1'and yg[-1]=='1'and yd[0]=='1')
        if r.context[1]!=0:
            if query('gap',-1):v=read('pulse',0,len(p))
            else:v=read('gap',0,len(g)-1)
        elif p and not query('pulse',-1):v=read('pulse',0,len(p)-1)
        else:v=read('late',0,len(d))
        need(v==result(r,binary),'policy error',r,v,asked)
        need(rec.setdefault((r.context,tuple(asked)),v)==v)
        paths[num]+=1
    # A constant context and width give a five-run or three-run one-variable problem.
    case=[p for p in rows if p.bench=='fifo'and p.mode==1 and
          p.corner==T.fifo.CORNERS[0]and p.skew>=375 and p.x==0 and p.y==1]
    need(len({(p.context,p.pulse,p.late)for p in case})==1)
    labels=[result(x,binary)for x in sorted(case,key=lambda x:x.skew)]
    changes=sum(i!=j for i,j in zip(labels,labels[1:]))
    need(max(paths)==changes.bit_length()==(2 if binary else 3))
    return dict(size=counts,total=len(pairs),thresholds={k:T.slim(by[k][0])for k in AXES},
                witness=pairs,adaptive=max(paths),path_steps=dict(paths),
                readout=[(list(key),list(code),v)for (key,code),v in sorted(answers.items())],
                branches=[(list(key),list(history),v)for (key,history),v in sorted(rec.items())])
def run(write=False):
    r=T.load()
    need(len(r)==32296)
    out=dict(labels=T.report(r))
    for norm in [False,True]:
        for binary in [False,True]:
            key=('scaled'if norm else 'absolute')+('_binary'if binary else '_fine')
            out[key]=decision(r,norm,binary)
    if write:FILE.write_bytes(T.fifo.pack(out))
    need(FILE.read_bytes()==T.fifo.pack(out))
    return out
if __name__=='__main__':
    out=run('--write'in sys.argv)
    print(out.pop('labels'))
    for k,r in out.items():print(k,r['size'],r['total'],r['adaptive'],r['path_steps'])
