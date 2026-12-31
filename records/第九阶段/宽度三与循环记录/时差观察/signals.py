"""Signal alphabet when the only available advance information is d.
Each label is a function of d, shared by all senders, corners and modes.
A conflict at lead h has first-disagreement time > min(deadlines)-h.
"""
from itertools import combinations
from collections import defaultdict,Counter
from bisect import bisect_left
import sys
from meter import need
import online as O
T=O.T
FILE=T.fifo.EVIDENCE/'signals.json'
def edges(rows,pairs):
    s={}
    for gap,i,j,t in pairs:
        a=rows[i].r.late;b=rows[j].r.late
        if b<a:i,j,a,b=j,i,b,a
        if gap>=99:continue
        need(a!=b)
        k=(a,b)
        if k not in s or s[k][0]>gap:s[k]=gap,i,j,t
    return s
def solve(V,details,h):
    # Outgoing neighbours have to be a suffix. Check the condition on
    # the actual graph, then colour using longest chain length.
    first={x:O.INF for x in V};count=0
    for (a,b),(s,i,j,t)in details.items():
        if s<h:
            first[a]=min(first[a],b);count+=1
    need(sum(len(V)-bisect_left(V,first[x])for x in V)==count,'not nested on the right')
    height={};chains={}
    for b in V:
        j=max((a for a in height if first[a]<=b),key=lambda a:height[a],default=None)
        height[b]=1 if j is None else height[j]+1
        chains[b]=[b] if j is None else chains[j]+[b]
    top=max(chains.values(),key=len)
    need(len(top)==max(height.values()))
    need(all(height[a]<height[b]for (a,b),(s,*_)in details.items()if s<h))
    need(all(details[a,b][0]<h for a,b in combinations(top,2)))
    return height,top,count
def schedule(rows,pairs,corner=None):
    V=sorted(set(x.r.late for x in rows))
    need(V==list(range(0,1201,5)))
    details=edges(rows,pairs)
    events=sorted({0}|{max(0,s+1)for s,*_ in details.values()})
    table=[];old=None
    for h in events:
        palette,chain,size=solve(V,details,h)
        if old==len(chain):continue
        old=len(chain)
        table.append((h,chain,size))
    result=[]
    for i,(h,chain,size)in enumerate(table):
        end=table[i+1][0]-1 if i+1<len(table)else 99
        palette,test,_=solve(V,details,end)
        need(len(test)==len(chain))
        # lower bound at the first lead, upper at the last
        dual=[]
        for a,b in combinations(chain,2):
            s,u,v,t=details[a,b]
            x=rows[u];y=rows[v]
            need(s<h and O.obs(x,min(x.deadline,y.deadline)-h)==O.obs(y,min(x.deadline,y.deadline)-h))
            dual.append((a,b,O.ident(x),O.ident(y),t,s))
        changes=[]
        for z in V:
            if not changes or changes[-1][1]!=palette[z]:changes.append((z,palette[z]))
        need(len(changes)==len(chain))
        need(all(palette[xx]==sum(x<=xx for x,y in changes) for xx in V))
        result.append(dict(lead=h,through=end,price=len(chain),levels=changes,
                    chain=chain,witness=dual,conflicts_at_start=size))
    return result
def compute(binary):
    rows=O.history()
    pairs=O.collect(rows,binary)
    return dict(shared=schedule(rows,pairs),
        **{c:schedule(rows,[p for p in pairs if rows[p[1]].r.corner==c],c)for c in T.REF})
def run(write=False):
    d={'fine':compute(False),'binary':compute(True)}
    if write:FILE.write_bytes(T.fifo.pack(d))
    need(FILE.read_bytes()==T.fifo.pack(d))
    return d
if __name__=='__main__':
    for k,s in run('--write'in sys.argv).items():
        for c,table in s.items():print(k,c,[(r['lead'],r['price'])for r in table])
        for row in s['shared']:print(k,[row[a]for a in ('lead','through','price','chain','levels')])
