"""Recover a periodic counting law from a complete, finite rectangular prefix.
Event identity classes (one action key per occurrence) are the observation.
There are no preselected inputs, merges, acknowledgments or release positions.
The event graph is read structurally; guards must be true, updates empty.
"""
from random import Random
from collections import Counter
from itertools import product
from copy import deepcopy
import sys
from common import V3,need,origin,load
import distances as ds


def clip(d,box):
    return tuple(tuple(min(w,box[j]) for j,w in enumerate(row)) for row in d)


def least(d):
    m=len(d)
    ans=[max(1,max(r[j] for r in d)) for j in range(m)]
    for i,j,w in ds.covers(d):ans[j]=max(ans[j],1+w)
    need(ds.feasible(ans,d),'invalid minimum box')
    return tuple(ans)


def complete(observed,box):
    m=len(observed)
    need(len(box)==m and all(type(h)==int and h>=1 for h in box),'positive depths')
    d=tuple(map(tuple,observed))
    ds.validate(d)
    need(clip(d,box)==d and ds.feasible(box,d),'not a rectangular prefix')
    edges=[(i,j,v) for i,row in enumerate(d) for j,v in enumerate(row)
           if i!=j and v<box[j]]
    greatest=ds.shortest(m,edges)
    other=tuple(tuple(min(box[j]+1,w) if w is not None else box[j]+1
                       for j,w in enumerate(row)) for row in greatest)
    ds.validate(other)
    need(clip(other,box)==d and ds.feasible(box,other),'completion mismatch')
    result=dict(depth=box,observed=d,unique=d==other)
    if d==other:
        need(greatest==d,'incomplete upper')
        result.update(distances=d,covers=ds.covers(d),least=least(d))
    else:
        i,j=next((i,j) for i in range(m) for j in range(m) if d[i][j]!=other[i][j])
        result.update(alternatives=[d,other],
           witness=dict(hold=i,count=j,stop=box[j],more=box[j]+1))
    return result


def prefix(d,box,seed=0):
    """A guard-free finite GES. Each occurrence has an anonymous action key.
    Serial event tokens are synthetic coordinates; there is no CHP source.
    """
    ds.validate(d)
    m=len(d)
    need(m==len(box) and min(box)>=1 and ds.feasible(box,d),'source box')
    root='Control'
    places=[(i,z) for i in range(m) for z in range(1,box[i]+1)]
    rng=Random(seed)
    rng.shuffle(places)
    order=list(range(m))
    rng.shuffle(order)
    keys=['a'+str(z).zfill(2) for z in order]
    ids={z:'v'+str(t) for t,z in enumerate(places)}
    edges=set()
    for i,z in places:
        if z>1:edges.add((ids[i,z-1],ids[i,z]))
    for i,j,b in ds.covers(d):
        for z in range(1,box[j]+1):
            if z>b:edges.add((ids[i,z-b],ids[j,z]))
    bundles=[dict(alternatives=[i],target=j) for i,j in sorted(edges)]
    rng.shuffle(bundles)
    entries=sorted(set(ids.values())-{j for i,j in edges})
    exits=[[i] for i in sorted(set(ids.values())-{i for i,j in edges})]
    events=[dict(id=ids[i,z],label='action',action=keys[i],process=root,tokens=[q,q])
            for q,(i,z) in enumerate(places)]
    def const(v):return {i:deepcopy(v) for i in ids.values()}
    obj=dict(schema='finite_process_ges_v1',name=root,rounds=1,
        ebes=dict(events=events,bundles=bundles,disabling=[]),
        V={},nu_0={},guards=const(True),raw_guards=const('true'),updates=const({}),raw_updates=const({}),
        delay_units={},choices=[],domains={},ports={},entry=entries,exit_clauses=exits,
        processes=[dict(name=root,activation='root',entry=entries,exit_clauses=exits,restart=False)],
        normalization=dict(applied=False,diagnostics=[],sub_processes=[],main_process=root,
          origin='Synthetic occurrence indices. One finite acyclic experiment, no CHP source.'))
    return obj,keys


def causal(g):
    """Reject unobserved guards, incompatible relabellings, implicit feedback,
    conflicts and all nontrivial update or restart semantics.
    """
    need(g['schema']=='finite_process_ges_v1' and g['rounds']==1 and
         not any(g.get(k) for k in ('domains','delay_units','signals','ports','V','nu_0','choices',
                                     'signal_rules')) and len(g['processes'])==1,'not a finite causal table')
    h=g['ebes']
    records=h['events']
    names=[z['id'] for z in records]
    ids=set(names)
    need(1<=len(records)<=512 and len(ids)==len(records) and not h['disabling'] and
         all(type(i)==str and i for i in names),'events')
    need(all(z['label']=='action' and type(z['action'])==str and z['action'] and
             z['process']==g['name'] for z in records),'observation')
    for table,expect in [('guards',True),('raw_guards','true'),('updates',{}),('raw_updates',{})]:
        need(set(g[table])==ids and all(type(s)==type(expect) and s==expect for s in g[table].values()),
             table+' outside the guard-free experiment')
    raw={i:set() for i in ids}
    for b in h['bundles']:
        need(len(b['alternatives'])==1 and not b.get('feedback') and b.get('kind','bundle')=='bundle'
             and b['alternatives'][0] in ids and b['target'] in ids,'not an ordinary causal edge')
        raw[b['target']].add(b['alternatives'][0])
    end=[[i] for i in sorted(ids-set().union(*raw.values()))]
    entry=[i for i in ids if not raw[i]]
    root=g['processes'][0]
    need(root['name']==g['name'] and not root['restart'] and root['activation']=='root' and
         sorted(g['entry'])==sorted(root['entry'])==sorted(entry) and
         sorted(g['exit_clauses'])==sorted(root['exit_clauses'])==end,'experiment boundary')
    order={}
    while len(order)<len(ids):
        remain=ids-set(order)
        take=[i for i in sorted(remain) if not raw[i]&remain]
        need(take,'cycle')
        for i in take:order[i]=raw[i].union(*(order[p] for p in raw[i]))
    key={e['id']:e['action'] for e in records}
    by={}
    for i in order:by.setdefault(key[i],[]).append(i)
    for row in by.values():need(all(a in order[b] for a,b in zip(row,row[1:])),'identity is not a chain')
    return order,by


def infer(g):
    order,by=causal(g)
    labels=sorted(by)
    m=len(labels)
    need(2<=m<=96,'action count')
    groups=[by[k] for k in labels]
    h=tuple(map(len,groups))
    d=[[next((k for k,t in enumerate(group) if r[0] in order[t]),len(group))
        if r is not group else 0 for group in groups] for r in groups]
    # Count all compulsory earlier occurrences, not just the first.
    for i,x in enumerate(groups):
        for j,y in enumerate(groups):
            for z,t in enumerate(y,1):
                k=z-1 if i==j else max(z-d[i][j],0)
                need(order[t].intersection(x)==set(x[:k]),'nonstationary causal prefix')
    return dict(names=labels,identities=groups,events=len(order),**complete(d,h))


def place(g,full=False):
    """External placement as a read-back check only. Never a recognizer input."""
    sys.path.insert(0,str(V3))
    import chp_rges_rtl_compiler as cc
    import finite_ges
    r=cc.refine_ges(deepcopy(g))['rges']
    checked=cc.verify_rges_model(r)
    need(not checked['errors'],'v3 verification '+repr(checked['errors'][:2]))
    conversion=r['contract']['source_to_event']
    reverse={v:k for k,v in conversion.items()}
    roles=Counter(e['role'] for e in r['ebes']['events'])
    edges={(reverse[b['alternatives'][0]],reverse[b['target']]) for b in r['ebes']['bundles']}
    need(len(conversion)==len(reverse)==len(g['ebes']['events']) and
         edges=={(b['alternatives'][0],b['target']) for b in g['ebes']['bundles']},'R-GES edges')
    original={e['id']:e['action'] for e in g['ebes']['events']}
    need(all(e['label']==original[reverse[e['id']]] for e in r['ebes']['events']),
         'action identity changed')
    machine=finite_ges.Machine(g)
    order,by=causal(g)
    steps=[]
    for key in order:
        e=machine.by_id[key]
        need(machine._ready(e),'v3 rejects a topological move')
        machine._complete(e)
        steps.append(key)
    need(not machine.active,'not terminal')
    info=dict(status=r['contract']['status'],roles=roles,linear_execution=steps,
             edge_count=len(edges),source=origin(*(V3/(s+'.py') for s in
             ('chp_rges_rtl_compiler','finite_ges','chp_ges','signal_process'))))
    if full:info['rges']=r
    return info

def same_order(g,h):
    def positions(s):
        order,by=causal(s)
        mapped={u:(a,k) for a,row in by.items() for k,u in enumerate(row)}
        return {mapped[u]:{mapped[v] for v in t} for u,t in order.items()}
    return positions(g)==positions(h)


def check_box(d,box,seed=0,build=False):
    z=complete(clip(d,box),box)
    good=all(u<=h for u,h in zip(least(d),box))
    need(z['unique']==good,'horizon')
    if good:need(z['distances']==d,'distance')
    if build:
        data,keys=prefix(d,box,seed)
        v=infer(data)
        need(v['unique']==good,'order reconstruction')
        ordering=[keys.index(k) for k in sorted(keys)]
        if good:need(v['distances']==tuple(tuple(d[i][j] for j in ordering) for i in ordering),
                     'disordered keys')
        else:
            for alt in z['alternatives']:
                other,names=prefix(alt,box,seed)
                need(names==keys and same_order(data,other),'not the same occurrence order')
    return good


def census():
    count=Counter()
    for n in range(2,5):
        seen=set()
        pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
        opts=[[-1,0,1] if i<j else [-1,1] for i,j in pairs]
        for w in product(*opts):
            arcs=[(*p,z) for p,z in zip(pairs,w) if z>=0]
            d=ds.shortest(n,arcs)
            if any(None in row for row in d) or d in seen:continue
            seen.add(d)
            count['tables']+=1
            budget=least(d)
            for box in product(*(range(1,1+t) for t in budget)):
                if not ds.feasible(box,d):continue
                build=box==budget or n<4 or len(seen)%211==1
                hit=check_box(d,box,len(seen),build)
                count['prefixes']+=build
                count['tested']+=1
                count['unique' if hit else 'ambiguous']+=1
                need(hit==(box==budget),'least')
    need(count['tables']==count['unique']==4030,'short survey')
    return count


def scan(g):
    spec=infer(g)
    if spec['unique']:
        import sites
        d=spec['distances']
        pre=sites.primitive(d)
        spec.update(views=list(sites.initial_views(d,pre)),origins=list(sites.origins(d,pre)))
    return spec


if __name__=='__main__':
    import json
    from argparse import ArgumentParser
    p=ArgumentParser(description=__doc__)
    p.add_argument('input',help='a finite GES with action identities, or -')
    src=p.parse_args().input
    try:
        raw=json.load(sys.stdin) if src=='-' else load(src)
        print(json.dumps(scan(raw),indent=2))
    except (KeyError,IndexError,TypeError,ValueError,OSError) as exc:
        raise SystemExit('unsupported or invalid observation: '+str(exc))


