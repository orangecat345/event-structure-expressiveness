"""Read an unguarded finite GES observation, infer roles and return incidences,
check every reachable configuration and reproduce the cyclic contract independently.
A projection check, not an implementation of the protocol in RTL.
"""
from pathlib import Path
import sys,json,argparse
from itertools import product,combinations
from collections import Counter
from copy import deepcopy
import cyclic as cy
from cyclic import need,H,FULL,HERE
ROOT=HERE.parents[3]
WM=ROOT/'第九阶段'/'WaitMerge无模板推导'
V3=ROOT/'第六阶段'/'v3_verifier_and_compiler_workbench'
sys.path.insert(1,str(WM))
import horizon,blind,distances
SOURCE=HERE/'triangle.ges.json'

def graph(R):
    labels,_,_=cy.split(R,0)
    # A redundant independent marking for every pair: no cut legality predicate.
    arcs=[(i,3,0)for i in range(3)]+[(3,i,1)for i in range(3)]
    for b,t in enumerate(labels,4):
        arcs.extend([(3,b,0),(b,3,1)])
        arcs.extend((b,i,1)for i in range(3)if H[t]>>i&1)
    return arcs,len(labels)+4

def generate(R=FULL,seed=47):
    arcs,n=graph(R)
    d=distances.shortest(n,arcs)
    z,k=horizon.prefix(d,(2,)*4+(1,)*(n-4),seed)
    return z

def read(g):
    """The input carries occurrence identity, not input/output roles."""
    w=horizon.infer(g)
    need(w['unique'],'finite observation does not fix a stationary distance law')
    before,by=horizon.causal(g)
    who={x:a for a,t in by.items()for x in t}
    first={x for x,h in before.items()if not h}
    reg=sorted(who[x]for x in first)
    mids=[x for x,h in before.items()if h==first]
    need(len(reg)==3 and len(mids)==1,'three independent sources and one post required')
    mid=mids[0];post=who[mid]
    others=set(by)-set(reg+[post])
    need(len(by[post])==2 and by[post][0]==mid and all(len(by[k])==2 for k in reg)
         and all(len(by[k])==1 for k in others),'outside complete two-post observation')
    back={}
    for t in others:
        v=by[t][0]
        need(before[v]==first|{mid},'dependent or early return')
        back[t]=sum(1<<j for j,k in enumerate(reg) if v in before[by[k][1]])
    need(set(back.values())<=set(H),'unrecognized support')
    for j,k in enumerate(reg):
        need(before[by[k][1]]==first|{mid}|{by[t][0]for t,b in back.items()if b>>j&1},
             'additional registration constraints')
    need(before[by[post][1]]==set(before)-{by[post][1]},'incomplete next post')
    R=tuple(sum(x==b for x in back.values()) for b in H)
    cy.shape(R)
    keys=reg+[post]+sorted(others,key=lambda k:(back[k],k))
    a,n=graph(R)
    q=[w['names'].index(x)for x in keys]
    d=tuple(tuple(w['distances'][i][j]for j in q) for i in q)
    need(d==distances.shortest(n,a),'different cyclic completion')
    return R,keys,dict(occurrences=len(before),direct=len(w['covers']),depth=w['depth'],
        action_keys=keys,labels=cy.structure(R)[0],supports=[back[k]for k in keys[4:]],counts=R)

def markings(R,check=False):
    """Construct via the project place interpreter, recover x,y from enabled actions."""
    arcs,n=graph(R)
    g=distances.materialize(n,arcs)
    labels=cy.split(R,0)[0]
    masks=[]
    for row in g:
        Y=sum(1<<b for b in range(n-4)if row[4+b]>=0)
        T=sum(1<<i for i in range(3)if row[i]>=0)
        blocked=set()
        for b,t in enumerate(labels):
            if Y>>b&1:blocked.update(i for i in range(3) if H[t]>>i&1)
        X=sum(1<<i for i in range(3)if i not in blocked and not T>>i&1)
        masks.append((X,Y))
    need(masks[0]==(0,0) and len(set(masks))==len(masks),'control cut bijection')
    ref={masks[u]:(sum(1<<i for i in range(3)if row[i]>=0),row[3]>=0,
           {a:masks[v]for a,v in enumerate(row)if v>=0})for u,row in enumerate(g)}
    need(ref==cy.structure(R)[1],'different marked graph')
    if check:
        d=distances.recognize(g)
        s=blind.synthesize(g)
        need(d['distances']==distances.shortest(n,arcs) and
             distances.read_signs(s)==d['edges'],'marked system check')
        return ref,dict(actions=n,rows=len(g),raw_addresses=s['addresses'],external=s['cost'],
                        including_self=n+s['cost'],raw_edges=d['edges'])
    return ref

def all_ideals(g,R,keys,call_v3=True):
    """On this accepted fragment, the done set and active flag determine all
    remaining guard-free moves. Include the final event, not just its past.
    """
    before,by=horizon.causal(g)
    column={x:i for i,k in enumerate(keys)for x in by[k]}
    names,tab,_=cy.structure(R)
    F=by[keys[3]]
    if call_v3:
        sys.path.insert(0,str(V3))
        import finite_ges
    paths={frozenset():()}
    fold={frozenset():(0,0)}
    queue=[frozenset()]
    edges=0;checks=0
    for U in queue:
        enabled={x for x,P in before.items()if x not in U and P<=U}
        if call_v3:
            m=finite_ges.Machine(g)
            for x in paths[U]:
                need(m._ready(m.by_id[x]),'illegal source path')
                m._complete(m.by_id[x])
            need({k for k,e in m.by_id.items()if m._ready(e)}==enabled,'v3 readiness')
            checks+=len(m.by_id)
        if F[1] in U:
            need(not enabled and U==frozenset(before),'unexpected event past terminal')
            continue
        r=tab[fold[U]][2]
        need(set(r)=={column[x]for x in enabled}and len(r)==len(enabled),'missing occurrence')
        for x in sorted(enabled):
            V=U|{x}
            if V not in paths:paths[V]=paths[U]+(x,);queue.append(V)
            t=r[column[x]]
            need(fold.setdefault(V,t)==t,'noncommuting fold')
            if call_v3:
                # _complete does not evaluate guards or schedule other actions.
                # No effects or values in this fragment; check the successor state.
                active=m.active.copy();done=m.done[g['name']].copy()
                m._complete(m.by_id[x])
                need((len(V)==len(before)and not m.active and not m.done[g['name']])or
                     (len(V)<len(before)and m.active==active and m.done[g['name']]==V),'v3 step')
                m.active=active;m.done[g['name']]=done
            edges+=1
    window=[fold[z] for z in queue if F[0] in z and F[1] not in z]
    need(len(window)==len(tab) and set(window)==set(tab),'window not complete')
    return dict(ideals=len(queue),moves=edges,post_window=len(window),v3_queries=checks)

def replay(g,place=False):
    R,keys,summary=read(g)
    ref,phase=markings(R,True)
    r=all_ideals(g,R,keys,place)
    info=dict(fold=summary,occurrence=r,full_permission_phase=phase)
    if place:info['v3_placement']=horizon.place(g)
    for v in (False,True):
        f=cy.compile_cover(R,0,0,v)
        z=cy.validate(R,0,0,v,f,ref)
        if R==FULL:z['square']=cy.demo_square(f)
        info['erased' if v else 'history']=z
    return info

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('file',nargs='?',default=SOURCE,type=Path)
    a.add_argument('--place',action='store_true',help='also run guard-free source and R-GES validation in the local Guard workspace')
    x=a.parse_args()
    print(json.dumps(replay(json.loads(x.file.read_text(encoding='utf-8-sig')),x.place),ensure_ascii=False,indent=2))
