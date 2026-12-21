"""Endpoint-conditioned transport for finite zero-record diagrams."""
import json, sys
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from packing import system, propose, verify, examples

def strengthen(n,arcs,bad,terminals):
    """terminals maps each selected vertex to a bit mask on code supports."""
    cost,rows,ids,flow=system(n,arcs,bad,metadata=True)
    def var():
        cost.append(0)
        return len(cost)-1
    def equal(row):
        rows.append((0,row))
        rows.append((0,{i:-v for i,v in row.items()}))
    for f,mask in sorted(terminals.items()):
        assert 0<=f<n and 0<=mask<1<<n
        anc={f}
        while True:
            before=len(anc)
            anc.update(i for i,j,_ in arcs if j in anc)
            if len(anc)==before: break
        edges=[(i,j,k) for i,j,k in arcs if j in anc]
        groups=sorted({t&mask for t in ids if t>>f&1})
        by_node=defaultdict(dict)
        by_arc=defaultdict(dict)
        for g in groups:
            # Fix one initial code per distinct endpoint code. Along a fixed
            # path from an ancestor, deterministic updates cannot send one
            # ancestor code to two distinct endpoints.
            node={}
            for i in sorted(anc):
                for s in ids:
                    if not s>>i&1 or (i==f and s&mask!=g): continue
                    x=ids[s] if i==f else var()
                    node[i,s]=x
                    if i!=f: by_node[i,s][x]=-1
            for i,j,k in edges:
                if i==j: continue
                src={s:{x:-1} for (v,s),x in node.items() if v==i}
                dst={t:{x:-1} for (v,t),x in node.items() if v==j}
                for (key,s,t),y in flow.items():
                    if key!=k or s not in src or t not in dst: continue
                    a=var()
                    src[s][a]=1
                    dst[t][a]=1
                    by_arc[i,y][a]=-1
                for row in (*src.values(),*dst.values()): equal(row)
        for (_,s),row in by_node.items(): rows.append((0,{ids[s]:1,**row}))
        for (_,y),row in by_arc.items(): rows.append((0,{y:1,**row}))
    return cost,rows

def cases():
    for name,args in examples():
        if name=='X':
            yield "unsplit",args,{7:0}
            # All one-bit support tests, not an oracle for a preferred split.
            labels=('empty','b','d','c','da','ca','cb','f')
            for i,h in enumerate(labels):
                yield 'split_'+h,args,{7:1<<i}
        if name=='X_read':
            yield "read_split_da",args,{7:1<<4}


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    path=Path(__file__).with_name('transport.json')
    generate=sys.argv[1:]==['--solve']
    proofs={} if generate else json.loads(path.read_text(encoding='utf8'))
    scores={}
    for label,args,groups in cases():
        c,A=strengthen(*args,groups)
        if generate: proofs[label]=propose(c,A)
        value=verify(c,A,proofs[label])
        scores[label]=value
        print('endpoint',label,'rows',len(A),'columns',len(c),'exact',value)
    best=max(v for k,v in scores.items() if k.startswith('split_'))
    assert scores['unsplit']==F(7,3) and scores['read_split_da']==2 and best==F(5,2)
    print('best one-bit split',[k for k,v in scores.items() if v==best],best)
    if generate: path.write_text(json.dumps(proofs,separators=(',',':'))+'\n',encoding='utf8')
