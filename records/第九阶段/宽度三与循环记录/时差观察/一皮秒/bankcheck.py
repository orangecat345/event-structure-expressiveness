"""Independent certificate checks. Does not search for a price-minimising bank.
Checks rational separation, complete error-box decoding and adaptive decisions.
"""
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from collections import defaultdict,Counter
from bisect import bisect_right,bisect_left
import json,lzma,sys
import readout as A
from readout import R,T,P,E,need
import cover as H
from monitor import treemap,rank_walk
C=R.CORNERS
def coords(x):return x.gap,x.pulse,x.late
def answer(x,task):
    return '!'if task=='binary'and x.answer!='1'else x.answer
def price_lower(d,rows,task,kind):
    modes=['A','S']if kind=='mixed'else['A']if kind=='absolute'else['S']
    lower=F(d['start']);proof=[]
    need(len(d['dual'])==d['price']==len(d['bank']))
    need(all(s in modes and k in (0,1,2)for k,s,t in d['bank']))
    for p,q in d['dual']:
        a=rows[tuple(p)];b=rows[tuple(q)]
        need(a.context==b.context and answer(a,task)!=answer(b,task))
        box={}
        for i,(l,r)in enumerate(zip(coords(a),coords(b))):
            x,y=sorted((l,r))
            if y-x<=2*lower:continue
            for s in modes:
                unit=1 if s=='A'else T.REF[a.corner]
                box[i,s]=((x+lower)/unit,(y-lower)/unit)
        need(box)
        proof.append(box)
    for a,b in combinations(proof,2):
        for k in a.keys()&b.keys():
            x,y=a[k];u,v=b[k]
            need(y<=u or v<=x,task,kind,k,x,y,u,v)
def compact(rows):
    # Group coordinates before reading the bank. Different free contexts
    # retain their own required answers.
    data=defaultdict(dict)
    for x in rows.values():
        a=data[x.corner,coords(x)]
        need(a.setdefault(x.context,x.answer)==x.answer)
    return data
def tests(bank,corner):
    return [sorted(F(t)*(1 if s=='A'else T.REF[corner])for k,s,t in bank if k==i)for i in range(3)]
def decode(d,data,task):
    upper=F(d['stop'])
    cuts={c:tests(d['bank'],c)for c in C}
    @lru_cache(None)
    def rr(c,k,x):
        a=cuts[c][k]
        lo=bisect_right(a,x-upper)
        hi=bisect_left(a,x+upper)
        need(lo<=hi)
        return range(lo,hi+1)
    table=defaultdict(dict)
    for (c,v),contexts in data.items():
        for code in product(rr(c,0,v[0]),rr(c,1,v[1]),rr(c,2,v[2])):
            for ctx,y in contexts.items():
                z=y if task=='fine'or y=='1'else'!'
                prev=table[ctx].setdefault(code,z)
                need(prev==z,'ambiguous bank',d['start'],d['price'],task,ctx,code,v,prev,z)
    rr.cache_clear()
    return table
def enough(table,depth):
    # Finite recursion on exact coordinate comparisons, no bank assumptions.
    @lru_cache(None)
    def rec(p,k):
        labels=set(y for x,y in p)
        if len(labels)==1:return True
        if k==0 or len(labels)>1<<k:return False
        for j in range(3):
            cuts=sorted(set(x[j]for x,y in p))
            for r in cuts[1:]:
                l=tuple((x,y)for x,y in p if x[j]<r)
                v=tuple((x,y)for x,y in p if x[j]>=r)
                if rec(l,k-1)and rec(v,k-1):return True
        return False
    result=rec(tuple(sorted(table.items())),depth)
    rec.cache_clear()
    return result
def decision_lower(rows,task,limit):
    groups=defaultdict(dict)
    for key,x in rows.items():
        if key[0]not in ('gap1','skew1','pulse1'):continue
        if x.x or x.y!=1 or x.context[1]==0:continue
        if key[0]=='gap1'and x.first!=500:continue
        groups[x.context][coords(x)]=key
    for ctx,a in groups.items():
        groups0=defaultdict(dict)
        for x,k in a.items():
            groups0[k[0]][x[0]]=k
        selected=set()
        for i,s in groups0.items():
            t=sorted(s)
            for j,k in zip(t,t[1:]):
                if answer(rows[s[j]],task)==answer(rows[s[k]],task):continue
                for book in groups0.values():
                    if j in book:selected.add(book[j])
                    if k in book:selected.add(book[k])
        # Reduce only by producing another verifiable obstruction.
        def view(s):return {coords(rows[k]):answer(rows[k],task)for k in s}
        if selected and not enough(view(selected),limit-1):
            for item in sorted(selected):
                if len(selected)>1 and not enough(view(selected-{item}),limit-1):selected.remove(item)
            return sorted(selected)
    raise AssertionError(('no witness',task,limit))
def upper(table,limit):
    worst=0
    for ctx,p in table.items():
        t=treemap(p,limit)
        for code,y in p.items():
            out,n=rank_walk(t,code)
            need(out==y)
            worst=max(worst,n)
    return worst
def errors(rows):
    # A data pair at the first late threshold is common to both tasks.
    x,y=[('late1',0,4+4*d+3)for d in (559,560)]
    a=rows[x];b=rows[y]
    need(a.context==b.context and a.answer=='1'and b.answer=='?'and
        max(abs(i-j)for i,j in zip(coords(a),coords(b)))==1)
    return x,y
def check():
    rows=H.load()
    data=compact(rows)
    cert=json.loads(lzma.decompress(H.FILE.read_bytes()))
    stats=dict(points=len(data),impossible=errors(rows))
    need(set(cert)=={'binary','fine'} and len(rows)==145240)
    for task,q in cert.items():
        limit=3 if task=='binary'else 4
        index=decision_lower(rows,task,limit)
        print(task,'adaptive lower',limit,index,flush=True)
        stats[task+'_obstruction']=index
        need(set(q['curves'])=={'absolute','scaled','mixed'})
        for kind,vs in q['curves'].items():
            t=F(0);note=[]
            for d in vs:
                need(t==F(d['start'])<F(d['stop']))
                t=F(d['stop'])
                price_lower(d,rows,task,kind)
                table=decode(d,data,task)
                n=upper(table,limit)
                need(n==limit)
                note.append([d['start'],d['price'],sum(map(len,table.values())),n])
            need(t==F(1,2))
            print(task,kind,len(vs),'OK',flush=True)
            stats[task+'_'+kind]=note
    return stats
if __name__=='__main__':print(check())
