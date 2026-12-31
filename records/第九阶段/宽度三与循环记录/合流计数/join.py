"""One-shot rendezvous between explicit returns. The output is a Mealy event.
A cell knows its own old symbol and the arriving input name. It never reads
another cell during update. The output decoder sees all cells and the name.
"""
from itertools import product
from math import prod
from collections import defaultdict
import argparse
def need(ok,*why):
    if not ok:raise ValueError(*why or ('rendezvous check failed',))
def cost(n):
    need(n>=1)
    h=3**(n//2)*2**(n%2)
    return {'n':n,'shared':n,'private':2**n if n>1 else 1,'persistent':h,
        'pairs':min(2**(n-1),h),'cell_bits':n-1,'persistent_bits':n,
        'repeats':2**n}
def selected(s):
    while s:
        i=(s&-s).bit_length()-1
        yield i
        s&=s-1
def bank(ids,kind):
    ids=tuple(ids)
    if kind=='sum':f=tuple(x.bit_count()for x in range(1<<len(ids)))
    elif kind=='xor':f=(0,1,1,0)
    elif kind=='or':f=(0,1,1,1)
    elif kind=='mod':f=tuple(x.bit_count()%len(ids)for x in range(1<<len(ids)))
    else:raise ValueError(kind)
    return ids,f
def design(n,kind):
    if kind=='path':return [bank((i,i+1),'xor')for i in range(n-1)]
    if kind=='pairs':return [bank(range(i,min(n,i+2)),'sum')for i in range(0,n,2)]
    if kind=='private':return [bank([i],'sum')for i in range(n)]
    if kind=='shared':return [bank(range(n),'mod')]
    if kind=='held':return [bank(range(n),'sum')]
    if kind=='or2'and n==2:return [bank(range(n),'or')]
    raise ValueError(kind)
def install(n,cells,repeats=False):
    updates=[];width=0
    for ids,f in cells:
        need(len(set(ids))==len(ids)and set(ids)<=set(range(n)))
        width=max(width,len(ids));need(len(f)==1<<len(ids))
        d={}
        for s in range(len(f)):
            for j,i in enumerate(ids):
                if s>>j&1 and not repeats:continue
                v=f[s|1<<j]
                need(d.setdefault((f[s],i),v)==v,'local update conflict',ids,f,s,i)
        updates.append(d)
    return updates,width
def labels(n,cells):
    # Evaluate all cuts by projections, independently of the transition table.
    return [tuple(f[sum(((s>>i)&1)<<j for j,i in enumerate(ids))] for ids,f in cells)
            for s in range(1<<n)]
def simulate(n,cells,persist=False,repeats=False):
    # All reachable states and transitions. After a complete capture, B clears
    # every bank to its stipulated seed. B is never an admission test.
    updates,width=install(n,cells,repeats)
    codes=labels(n,cells);full=(1<<n)-1
    lamps={};decode={};edges=0;fires=0
    for s,z in enumerate(codes):
        if persist:need(lamps.setdefault(z,s==full)==(s==full),'lamp',z,s)
        for i in range(n):
            if not repeats and s>>i&1:continue
            t=s|1<<i
            out=t==full and s!=full
            need(decode.setdefault((z,i),out)==out,'conflicting outputs',s,i,z)
            actual=tuple(d.get((v,i),v) for v,d in zip(z,updates))
            need(actual==codes[t],'wrong update',s,i,z)
            edges+=1;fires+=out
    need(fires==n)
    return dict(states=len(set(codes)),bits=sum((len(set(f))-1).bit_length()for _,f in cells),
                max_writers=width,edges=edges,fire_edges=fires,returns=1)
def describe(n,kind):
    cells=design(n,kind);cs=labels(n,cells)
    v=simulate(n,cells)
    print(kind,n,v)
    if n<=6:
        for s,z in enumerate(cs):
            items=[str(i)for i in selected(s)]
            last=[str(i) for i in range(n)if s^((1<<n)-1)==1<<i]
            print(' '.join(items)or '-',z,'notify on',','.join(last)or '-')
def check():
    rows={}
    for n in range(1,13):
        c=cost(n);h=c['persistent']
        a=simulate(n,design(n,'path'));b=simulate(n,design(n,'pairs'),True)
        need(a['states']==2**(n-1)and a['bits']==n-1)
        need(b['states']==h and b['bits']==n)
        need(min(a['states'],b['states'])==c['pairs'])
        need(simulate(n,design(n,'private'),True,True)['states']==2**n)
        if n<=9:
            need(simulate(n,design(n,'held'),True)['states']==n+1)
            need(simulate(n,design(n,'shared'))['states']==n)
        rows[n]=[a,b]
    need(simulate(2,design(2,'or2'))['states']==2)
    # Three-cell count + parity alternative on odd n.
    for n in range(3,12,2):
        cells=[bank([0,1],'sum'),bank([1,2],'xor')]+[
            bank([i,i+1],'sum')for i in range(3,n,2)]
        v=simulate(n,cells,True)
        need(v['states']==cost(n)['persistent']and v['bits']==n)
    for n in range(1,9):
        for mode in ['path','shared']+(['or2']if n==2 else[]):
            for lamp,repeat in [(True,False),(False,True)]:
                try:simulate(n,design(n,mode),lamp,repeat)
                except ValueError:pass
                else:raise ValueError('admitted invalid observation',n,mode,lamp,repeat)
    return rows
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('n',nargs='?',type=int,default=6)
    a.add_argument('--table',choices=['private','held','shared','path','pairs','or2'])
    x=a.parse_args();need(1<=x.n<=16,'display range is 1..16')
    if x.table:describe(x.n,x.table)
    else:print(cost(x.n))
