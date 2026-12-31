"""CHP examples through the existing v3 front end, then a deliberately
rejecting check of the one-round, unguarded rendezvous fragment."""
from pathlib import Path
from itertools import product,combinations
from hashlib import sha256
import sys,json
HERE=Path(__file__).resolve().parent
E=HERE/'evidence'
GUARD=HERE.parents[5]
WORK=GUARD/'第六阶段'/'v3_verifier_and_compiler_workbench'
TWO=HERE.parents[2]/'evidence'/'intent.json'
def need(q,*reason):
    if not q:raise ValueError(*reason or ['contract failed'])
def encode(z):
    return (json.dumps(z,sort_keys=True,ensure_ascii=False,indent=1)+'\n').encode('utf8')
def form(n,bits=1):
    if n==2:return json.loads(TWO.read_bytes())['source'].replace('width=1',f'width={bits}')
    return (''.join(f'port in P{i} : word [width={bits}];\n'for i in range(n))+
        f'port out O : word [width={bits}];\n'+''.join(f'var x{i} : word = 0;\n'for i in range(n))+
        'process Gather = *[ ('+' * '.join(f'P{i}?(x{i})'for i in range(n))+') ; O!(x0) ]\n')
def front(n,bits=1):
    sys.path.insert(0,str(WORK))
    import chp_rges_rtl_compiler as c
    m=WORK/'chp_rges_rtl_compiler.py'
    need(Path(c.__file__).resolve()==m.resolve())
    text=form(n,bits)
    g=c.encode_chp_to_ges(c.Parser(text).parse_module())
    return dict(frontend=sha256(m.read_bytes()).hexdigest(),chp=text,ges=g)
def path(n,bits):
    return E/(f'input{n}.json'if bits==1 else f'input{n}-w{bits}.json')
def read(n,compare=False,bits=1):
    if (n,bits)==(2,1):
        q=json.loads(TWO.read_bytes())
        if compare:
            g=front(n)['ges'];key='decomposed_chp'
            need(q['ges']['normalization'][key].rstrip('\n')==g['normalization'][key].rstrip('\n'))
            g['normalization'][key]=q['ges']['normalization'][key]
            need(q['ges']==g,'two-way mismatch')
        return q['ges']
    raw=path(n,bits).read_bytes()
    if compare:need(raw==encode(front(n,bits)),n,bits,'compiler snapshot mismatch')
    q=json.loads(raw)
    need(q['chp']==form(n,bits))
    return q['ges']
def extract(g):
    need(g['schema']=='finite_process_ges_v1'and len(g['processes'])==1 and g['rounds']==1
         and not(g['delay_units']or g['domains']or g.get('signals')),'domain')
    owner=g['processes'][0];graph=g['ebes']
    events={i['id']:i for i in graph['events']}
    need(len(events)==len(graph['events'])and not graph['disabling']and not g['choices'],'choice')
    need(set(g['guards'])==set(g['updates'])==set(events) and
         all(x is True for x in g['guards'].values()),'guard')
    need(owner['activation']=='root'and owner['restart']is True and
         all(a['process']==owner['name']for a in events.values()),'process')
    recv={k:e['channel']for k,e in events.items()if e['label']=='recv'}
    bar=[k for k,e in events.items()if e['label']=='barrier']
    out=[k for k,e in events.items()if e['label']=='send']
    n=len(recv)
    need(n>=2 and len(events)==n+2 and len(bar)==len(out)==1,'actions')
    bar=bar[0];out=out[0];channel=events[out]['channel']
    need('channel'not in events[bar]and len(set(recv.values())|{channel})==n+1,'channels')
    bits=g['ports'][channel][2]
    need(type(bits)is int and bits>0 and g['ports']=={x:['in','word',bits]for x in recv.values()}|{channel:['out','word',bits]},'ports')
    need(set(g['entry'])==set(owner['entry'])==set(recv)and
            g['exit_clauses']==owner['exit_clauses']==[[out]],'roots')
    b=graph['bundles']
    pairs=[(q['alternatives'][0],q['target'])for q in b if len(q['alternatives'])==1]
    need(len(pairs)==len(b)==n+1 and set(pairs)=={(r,bar)for r in recv}|{(bar,out)},'causality')
    load={};a=g['updates']
    need(not a[bar],'barrier write')
    for k,v in recv.items():
        need(len(a[k])==1,'load')
        dst=list(a[k])[0]
        need(a[k][dst]=={'var':v+'.payload'}and dst not in load and '.'not in dst,'local read')
        load[dst]=v
    need(set(g['V'])==set(g['nu_0'])==set(load)|{x+'.payload'for x in g['ports']}
          and set(g['V'].values())=={'word'},'variables')
    payload=channel+'.payload'
    need(set(a[out])=={payload}and a[out][payload].get('var')in load and len(a[out][payload])==1,'result')
    ports=sorted(recv.values())
    return dict(inputs=ports,out=channel,bits=bits,selected=ports.index(load[a[out][payload]['var']]),
                starts=sorted(recv),barrier=bar,send=out)
def walk(g):
    roles=extract(g);p=roles['inputs'];n=len(p)
    # All input subsets are cuts, since each input has no prerequisites
    # and all writes are distinct. Check every enable and every derivative.
    index={e['channel']:e['id']for e in g['ebes']['events']if e['label']=='recv'}
    keys=[index[x]for x in p]
    bar=roles['barrier'];out=roles['send']
    before={x:set()for x in keys+[bar,out]}
    for line in g['ebes']['bundles']:before[line['target']].update(line['alternatives'])
    initial=frozenset()
    agenda=[initial];seen=set();edges=0
    while agenda:
        s=agenda.pop()
        if s in seen:continue
        seen.add(s)
        cand={k for k,r in before.items()if k not in s and r<=s}
        inputs=s&set(keys)
        want=(set(keys)-s if len(inputs)<n else {bar} if bar not in s else {out}if out not in s else set())
        need(cand==want,(s,cand,want))
        edges+=len(cand)
        agenda.extend(s|{k}for k in cand)
    need(len(seen)==(1<<n)+2 and edges==n*(1<<(n-1))+2)
    orders=[keys,keys[::-1]]
    for vals in product(range(2),repeat=n):
        for seq in orders:
            d=dict(g['nu_0'])|{x+'.payload':v for x,v in zip(p,vals)}
            for a in seq+[bar,out]:d.update({x:d[y['var']]for x,y in g['updates'][a].items()})
            need(d[roles['out']+'.payload']==vals[roles['selected']])
    q=1<<roles['bits']
    for u in range(q):
        d=dict(g['nu_0'])|{x+'.payload':u if i==roles['selected']else q-1-u for i,x in enumerate(p)}
        for a in keys[::-1]+[bar,out]:d.update({x:d[y['var']]for x,y in g['updates'][a].items()})
        need(d[roles['out']+'.payload']==u)
    return dict(roles=roles,cuts=len(seen),edges=edges,binary_valuations=1<<n,selected_words=q)
if __name__=='__main__':
    for n in (2,6,9):print(walk(read(n)))
