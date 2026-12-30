"""Exhaustive small-controller enumeration from the explicit labelled graph.
Assign a successor only on its first legal use. Name new codes in discovery
order. Ignore unused transitions. No theorem about the expected table is used.
"""
from collections import Counter,defaultdict
from itertools import product
import pes
from square import need

def search(P,K,w):
    G,Z,_=pes.graph(P)
    y=P['label']
    out=[Z[-1]];delta={}
    count=Counter();used=Counter()
    def visit():
        count['nodes']+=1
        reach=defaultdict(set);reach[-1].add(0);todo=[(-1,0)]
        pending={}
        for e,c in todo:
            for a,v in G[e]:
                key=c,y[a]
                if key not in delta:
                    if pending.setdefault(key,Z[v])!=Z[v]:
                        count['wrong_bit']+=1
                        return
                    continue
                d=delta[key]
                if out[d]!=Z[v]:
                    count['wrong_bit']+=1
                    return
                if d not in reach[v]:
                    if len(reach[v])>=w:
                        count['too_wide']+=1
                        return
                    reach[v].add(d);todo.append((v,d))
        if pending:
            key,b=min(pending.items(),key=lambda t:out.count(t[1]))
            for d,t in enumerate(out):
                if t==b:
                    delta[key]=d
                    visit()
            if len(out)<K:
                delta[key]=len(out);out.append(b)
                visit()
                out.pop()
            delta.pop(key,None)
            return
        need(len(reach)==len(G)and {v for e,v in todo}==set(range(len(out))),'partial reach')
        count['solutions']+=1
        used[(len(out),max(map(len,reach.values())),len(delta))]+=1
    visit()
    return dict(cap=K,width=w,counts=dict(count),tables=[[*h,v]for h,v in sorted(used.items())])
