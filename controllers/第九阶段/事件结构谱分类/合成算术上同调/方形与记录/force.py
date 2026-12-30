"""Construct witnesses from a candidate controller, without enumerating schedules.
All indexing of factors and states starts at 0. The input is a table with
'params', 'initial', 'out' and 'next'. The alphabet for each axis is NGPRS.
A failure is reported on a legal trace. Success is a witness, not full checking.
"""
from itertools import islice,product
from math import prod
from pathlib import Path
import json,argparse
from square import need,table,steps,coarse,trace,obs,arc,sync,shuffles
ALPH='NGPRS'

def build(params,H):
    H=set(H)
    A=[list(range(p+1) if i in H else table(k,p))for i,(k,p)in enumerate(params)]
    need(H<=set(range(len(A))),'unknown factor')
    X=list(product(*A));idx={x:i for i,x in enumerate(X)}
    out=[];delta=[]
    for x in X:
        out.append([int(z>0)if i in H else obs(k,z)for i,((k,p),z)in enumerate(zip(params,x))])
        row=[]
        for i,(k,p)in enumerate(params):
            for a in ALPH:
                try:v=(coarse if i in H else steps)(k,p,x[i],a)
                except ValueError:row.append(None);continue
                row.append(idx[x[:i]+(v,)+x[i+1:]])
        delta.append(row)
    return dict(params=params,initial=0,out=out,next=delta)

class Broken(Exception):
    pass

def witness(C,detail=False):
    params=C['params']
    q=len(params);K=len(C['out'])
    need(q and len(C['next'])==K and all(len(r)==5*q for r in C['next']),'shape')
    for k,p in params:table(k,p)
    start=(C['initial'],(0,)*q,())
    calls=0
    def check(s,x,h):
        if not (type(s)is int and 0<=s<K and list(C['out'][s])==[obs(k,z)for (k,p),z in zip(params,x)]):
            raise Broken(dict(trace=h,state=s,summary=x,expected=[obs(k,z)for (k,p),z in zip(params,x)]))
        return s,x,h
    def move(u,i,w):
        nonlocal calls
        k,p=params[i]
        s,x,h=u
        for a in w:
            calls+=1
            v=steps(k,p,x[i],a)
            x=x[:i]+(v,)+x[i+1:]
            h=h+((i,a),)
            s=C['next'][s][i*5+ALPH.index(a)]
            check(s,x,h)
        return s,x,h
    def contrast(u,v):
        # Given equal codes, returns only on a compatible pair.
        need(u[0]==v[0],'codes not equal')
        for i,((k,p),z,t)in enumerate(zip(params,u[1],v[1])):
            if z==t:continue
            need(obs(k,z)==obs(k,t),'missed current discrepancy')
            if min(z,t)>k:
                w='P'*(min(z,t)-k)
                move(u,i,w);move(v,i,w)
                raise AssertionError('possibly nondeterministic input table')

    def solve():
        x=y=check(*start)
        probes=[]
        for stage in range(q+1):
            contrast(x,y)
            H=[i for i,(v,u)in enumerate(zip(x[1],y[1]))if v!=u]
            costs=[p+1 if i in H else k+p+1 for i,(k,p)in enumerate(params)]
            T=prod(costs)
            probes.append(dict(different=H,price=T))
            if T<=K:break
            seen={};jump=False
            for choice in islice(product(*(range(t)for t in costs)),K+1):
                u=x;v=y
                for i,(k,p)in enumerate(params):
                    a=choice[i]
                    if i in H:
                        m,n=sync(k,p,x[1][i],y[1][i]);w=m if a==0 else n+'N'*(a-1)
                    else:w=arc(k,p,x[1][i],a)
                    need(len(w)<=k+p+2,'depth')
                    u=move(u,i,w);v=move(v,i,w)
                need(u[0]==v[0],'updates ceased to be deterministic')
                if u[0]in seen:
                    old,first,second=seen[u[0]]
                    contrast(second,v)
                    need(all(old[i]==choice[i]for i in H),'missed differing local options')
                    x,y=first,v
                    need(sum(a!=b for a,b in zip(x[1],y[1]))>len(H),'no growth')
                    jump=True;break
                seen[u[0]]=choice,u,v
            need(jump,'pigeonhole')
        else:raise AssertionError('unbounded diameter')
        for i in H:
            k,p=params[i]
            w=sync(k,p,x[1][i],y[1][i])[1]
            x=move(x,i,w);y=move(y,i,w)
        need(x[0]==y[0],'twin state')
        width=prod(params[i][1]for i in H)
        results=[];visited={}
        for orders in islice(product(*(shuffles(params[i][1])for i in H)),K+1):
            u,v=x,y
            for i,t in zip(H,orders):
                u=move(u,i,t);v=move(v,i,t)
            need(u[0]==v[0],'lost alignment')
            if u[0] in visited:
                contrast(visited[u[0]],v)
                raise AssertionError('missing endpoint witness')
            visited[u[0]]=v
            results.append(dict(orders=orders,code=u[0]))
        need(len(results)==width and T<=K,'width')
        for u in (x,y):
            need(all(sum(a==i for a,c in u[2])<=(q+1)*(k+p+2)
                  for i,(k,p)in enumerate(params)),'exceeded the declared depth')
        out=dict(result='witness',codes=K,forced_width=width,price=T,stages=probes,
                 transitions_read=calls,paired_prefixes=[x[2],y[2]],state=x[0],active=H)
        if detail:out['different_orders']=results
        return out
    try:return solve()
    except Broken as b:return dict(result='refuted',transitions_read=calls,**b.args[0])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('file',nargs='?',type=Path)
    cli.add_argument('--detail',action='store_true')
    cli.add_argument('--model',action='store_true')
    a=cli.parse_args()
    C=json.loads(a.file.read_text(encoding='utf-8-sig'))if a.file else build([(3,2),(7,2)],[0,1])
    print(json.dumps(C if a.model else witness(C,a.detail),indent=2))
