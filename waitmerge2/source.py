"""A small rejecting interpreter for a one-root finite_process_ges_v1 fragment.
Names and internal labels are discarded before exploring configurations. A send
is observed when posted. Acceptance of that send is a separate event.
"""
from itertools import product, combinations
from operator import xor, or_, and_, add, lshift, lt, ge, eq
from common import need

OPS = {'bxor':xor, 'bor':or_, 'band':and_, 'lt':lt, 'ge':ge, 'eq':eq, 'add':add, 'shl':lshift}


def expression(e, fields):
    if type(e) in (bool,int):
        return lambda _:e
    need(type(e) == dict and len(e)==1,'unsupported expression')
    op,t = next(iter(e.items()))
    if op=='var':
        i = fields.index(t)
        def get(row):
            need(row[i] is not None,'read before this round wrote the value')
            return row[i]
        return get
    need(op in OPS and len(t)==2,'unsupported binary op')
    f,h = (expression(a,fields) for a in t)
    return lambda row:OPS[op](f(row),h(row))


def erase(g):
    need(g['schema']=='finite_process_ges_v1' and len(g['processes'])==1 and g['rounds']==1
         and not (g['delay_units'] or g.get('signals') or g.get('domains')),
         'unsupported process')
    owner,eb = g['processes'][0],g['ebes']
    events,ports = eb['events'],g['ports']
    ids = [e['id'] for e in events]
    fields = list(g['V'])
    need(owner['activation']=='root' and owner['restart'] and set(ids)==set(g['updates'])==set(g['guards'])
         and len(set(ids))==len(ids) and all(e['process']==owner['name'] for e in events),'event domain')
    need(set(fields)==set(g['nu_0']) and set(g['V'].values())=={'word'},'field domain')
    need(all(d in ('in','out') and t=='word' and type(w)==int and w>=1
             for d,t,w in ports.values()),'unsupported ports')
    names = [c for d0 in ('in','out') for c,(d,t,w) in ports.items() if d==d0]
    widths = [ports[c][2] for c in names]
    n = len(ports)-1
    need(n>=1 and sum(d=='out' for d,t,w in ports.values())==1 and sum(widths[:-1])<=10,
         'expected finite input product and one output')
    payload = [fields.index(c+'.payload') for c in names]
    vis = []
    for e in events:
        op = e['label']
        if op in ('recv','send'):
            i = names.index(e['channel'])
            need((op=='recv')==(i<n),'port direction')
            vis.append(i)
        else:
            need(op in ('barrier','join','fork','assign','skip','select') and 'channel' not in e,
                 'unhandled action')
            vis.append(-1)
    need(sorted(i for i in vis if i>=0)==list(range(n+1)),'one occurrence per port required')
    need(g['exit_clauses']==owner['exit_clauses']==[[ids[vis.index(n)]]],'unsupported restart')
    incoming = [[] for _ in ids]
    block = [0 for _ in ids]
    for b in eb['bundles']:
        alt = set(b['alternatives'])
        need(alt and len(alt)==len(b['alternatives']),'empty or duplicate alternatives')
        incoming[ids.index(b['target'])].append(sum(1<<ids.index(p) for p in alt))
    disabling = set(map(tuple,eb['disabling']))
    for choice in g.get('choices',[]):
        need(all((i,j) in disabling for i,j in combinations(choice['heads'],2)),
             'choice metadata not backed by disabling')
    for i,j in disabling:
        need((j,i) in disabling,'directed disabling outside this interpreter')
        block[ids.index(i)] |= 1<<ids.index(j)
    for fam in incoming:
        for mask in fam:
            for i in range(len(ids)):
                if mask>>i&1:
                    need(mask & ~(block[i]|1<<i)==0,'incompatible alternatives required for a stable bundle')
    steps = []
    for j,eid in enumerate(ids):
        writes = [(fields.index(k),expression(f,fields)) for k,f in g['updates'][eid].items()]
        need({k for k,_ in writes}&set(payload)==({payload[n]} if vis[j]==n else set()),'payload writes')
        steps.append((1<<j,vis[j],block[j],incoming[j],expression(g['guards'][eid],fields),writes))
    return names,widths,payload,len(fields),steps


def explore(spec, word):
    names,widths,payload,size,steps = spec
    n = len(word)
    initial = (0,(None,)*size)
    graph, seen, todo = {},{initial:0},[initial]
    result = set()
    while todo:
        state = todo.pop()
        done,row = state
        here = seen[state]
        edges = {}
        if not (here>>n&1):
            for bit,a,block,pred,guard,updates in steps:
                if done & (bit|block) or not all(done&p for p in pred) or not guard(row):
                    continue
                nxt = list(row)
                if 0 <= a < n:
                    nxt[payload[a]]=word[a]
                saved = tuple(nxt)
                for j,f in updates:
                    nxt[j]=f(saved)
                if a==n:
                    result.add(nxt[payload[n]])
                dest = (done|bit,tuple(nxt))
                mask = here | (1<<a if a>=0 else 0)
                if dest not in seen:
                    seen[dest]=mask
                    todo.append(dest)
                need(seen[dest]==mask,'port mask inconsistent')
                edges[bit]=(a,dest)
            need(edges,'dead configuration before output')
        graph[state]=edges
    need(len(result)==1 and 0<=next(iter(result))<1<<widths[-1],'data nondeterministic or out of range')
    weak,quot = {},{}
    diamonds=0
    for state in sorted(graph,key=lambda x:-x[0].bit_count()):
        enabled = set()
        for b,(a,t) in graph[state].items():
            if a<0:
                enabled.update(weak[t])
            else:
                enabled.add(a)
        weak[state]=frozenset(enabled)
        need(quot.setdefault(seen[state],weak[state])==weak[state],'silent step changed visible readiness')
        for (b,(a,x)),(c,(d,y)) in combinations(graph[state].items(),2):
            if a>=0 and d>=0:
                need(c in graph[x] and b in graph[y] and graph[x][c][1]==graph[y][b][1],
                     'port actions fail to commute in source')
                diamonds+=1
    return quot,next(iter(result)),(len(graph),sum(map(len,graph.values())),diamonds)


def project(g):
    spec=erase(g)
    names,widths=spec[:2]
    masks = None
    totals = [0,0,0]
    rows=[]
    for word in product(*(range(1<<w) for w in widths[:-1])):
        table,y,stats = explore(spec,word)
        if masks is None:
            masks=table
        need(masks==table,'data-dependent visible control')
        rows.append([*word,y])
        totals=[a+b for a,b in zip(totals,stats)]
    n = len(widths)-1
    order=sorted(masks)
    matrix=[]
    for m in order:
        matrix.append([order.index(m|1<<a) if a in masks[m] else -1 for a in range(n+1)]
                      +[0 if m>>n&1 else -1])
    return dict(ports=names,widths=widths,rows=rows,visible_masks=order,matrix=matrix,
                aggregate_valued_checks=dict(zip(('nodes','edges','diamonds'),totals)))
