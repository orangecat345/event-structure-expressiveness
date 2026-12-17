"""Minimal partial deterministic protocol graphs. No timing or hidden actions."""

def graphs(n):
    full=(1<<n)-1
    collect={s:{f'a{i}':s|(1<<i) for i in range(n) if not s>>i&1} for s in range(full)}
    collect[full]={'notify':'W'}
    collect['W']={'ack':0}
    split={'idle':{'broadcast':0}}
    split.update({s:{f'ack{i}':s|(1<<i) for i in range(n) if not s>>i&1} for s in range(full)})
    split[full]={'free':'idle'}
    sel={'idle':{}}
    merge={'idle':{}}
    fifo={'idle':{},'wait':{'ack':'idle'}}
    for i in range(n):
        p,w=f'p{i}',f'w{i}'
        sel['idle'][f'accept{i}']=p
        sel[p]={f'notify{i}':w}
        sel[w]={f'ack{i}':'idle'}
        merge['idle'][f'in_notify{i}']=p
        merge[p]={'ack':w}
        merge[w]={f'free{i}':'idle'}
        fifo['idle'][f'in{i}']=p
        fifo[p]={f'out{i}':'wait'}
    return dict(FIFO=fifo,WaitMerge=collect,NatSplit=split,SelSplit=sel,ConfMerge=merge)

def count(g):
    reachable={next(iter(g))}
    while True:
        more=reachable|{v for s in reachable for v in g[s].values()}
        if more==reachable: break
        reachable=more
    assert len(reachable)==len(g)
    c=dict.fromkeys(g,0)
    while True:
        tags={}
        new={s:tags.setdefault(tuple(sorted((a,c[t]) for a,t in edges.items())),len(tags)) for s,edges in g.items()}
        if c==new: return len(tags)
        c=new
