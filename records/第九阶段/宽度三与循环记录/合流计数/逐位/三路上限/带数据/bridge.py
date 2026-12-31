"""Synthesize an arrival controller by its price contract for the given
CHP-derived GES fragment. Emit an exact reachable-state count, the chosen
writer sets and a concrete trace. No ordering of the environment is guessed.
"""
from payload import *
import argparse
def table(n,tag,port,q,clear,collect=False):
    net=bank(n,tag,port)
    k,r=prices(n)[tag]
    if n<=14:need(pair(n,net,port)==(k,r))
    need(q>=1)
    # The independent register holds reset datum zero before port delivery.
    # Once port is present all q values are possible, independently of control.
    states=k+(q-1)*r
    extra=1 if clear else q
    if collect:
        need(q*(1<<n)<=300000)
        valid={}
        for s in range(1<<n):
            z=code(net,s)
            for x in range(q if s&(1<<port)else 1):
                lamp=s==(1<<n)-1
                need(valid.setdefault((z,x,0),lamp)==lamp)
        need(len(valid)==states)
        end=code(net,(1<<n)-1)
        for x in range(extra):valid[end,x,1]=False
        need(len(valid)==states+extra)
    return dict(kind=tag,K=k,R=r,pre=states,after=extra,total=states+extra)
def design(g,q,clear=True):
    roles=extract(g);n=len(roles['inputs']);i=roles['selected']
    need(n>=2)
    need(type(q)is int and q>=1)
    choices=[table(n,t,i,q,clear)for t in prices(n)]
    low=min(a['total']for a in choices)
    ties=[a['kind']for a in choices if a['total']==low]
    result=dict(n=n,ports=roles['inputs'],selected=roles['inputs'][i],alphabet=q,ges_width=roles['bits'],
                full_word_alphabet=(q==1<<roles['bits']),
                clear_at_take=clear,choices=choices,optimum=low,ties=ties,designs={})
    for t in ties:
        net=bank(n,t,i)
        cells=[dict(op='XOR'if tag=='x'else'OR',writers=[roles['inputs'][j]for j in selected(h)])for tag,h in net]
        result['designs'][t]=dict(cells=cells,full=''.join(str(code(net,(1<<n)-1)>>j&1)for j in range(n)))
    return result
def trace(g,t,order,q,x,clear=True):
    d=extract(g);n=len(d['inputs']);p=d['selected']
    net=bank(n,t,p)
    need(sorted(order)==list(range(n))and 0<=x<q,'legal one-use round')
    state=0;seen=0;reg=0
    full=code(net,(1<<n)-1)
    def row(e,ready,done):
        return [e,''.join(str(state>>j&1)for j in range(n)),reg,ready,done]
    z=[row('reset',False,False)]
    for i in order:
        for j,(a,m)in enumerate(net):
            if m&(1<<i):
                if a=='o':state|=1<<j
                else:state^=1<<j
        if i==p:reg=x
        seen|=1<<i
        need(state==code(net,seen)and (state==full)==(seen==(1<<n)-1))
        z.append(row(d['inputs'][i],state==full,False))
    need(state==full and reg==x)
    if clear:reg=0
    z.append(row('F',False,True));state=reg=0
    z.append(row('B',False,False))
    return z
def cases():
    out=[]
    for n in (2,6,9):
        for q in (1,2,4,256):
            for u in (False,True):
                for tag in prices(n):
                    out.append([n,q,u,table(n,tag,0,q,u,True)])
                t=design(read(n,bits={4:2,256:8}.get(q,1)),q,u)
                expected={1:['triple'],2:['triple','pair','private']}.get(q,['private'])
                if n==2:expected=['pair']
                need(t['ties']==expected and t['full_word_alphabet']==(q!=1))
    return out
def controls():
    from copy import deepcopy
    data=read(6);d=extract(data);out=[]
    for name in ('choice','guard','causality','local read','result'):
        z=deepcopy(data)
        if name=='guard':z['guards'][d['barrier']]=False
        if name=='choice':z['ebes']['disabling']=[d['starts'][:2]]
        if name=='causality':z['ebes']['bundles'].pop(1)
        if name=='local read':z['updates']['p1']={'x0':{'var':'P1.payload'}}
        if name=='result':z['updates'][d['send']]={'O.payload':{'var':'old_value'}}
        try:extract(z)
        except ValueError as t:need(t.args[0]==name,t.args);out.append(name)
        else:raise ValueError('invalid GES accepted',name)
    g=deepcopy(data)
    g['updates'][d['send']]={'O.payload':{'var':'x4'}}
    inspected=walk(g)
    i=inspected['roles']['selected']
    need(i==4 and design(g,4)['selected']=='P4')
    for s in range(6):
        for t in ('triple','pair','private'):
            need(table(6,t,s,4,True,True)['pre']==table(6,t,0,4,True)['pre'])
    sample=trace(g,'private',[4,0,3,2,5,1],4,3)
    return dict(rejected=out,relocated=sample)
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('-n',type=int,choices=range(2,12),default=6)
    a.add_argument('--ges',type=Path)
    a.add_argument('--alphabet',type=int)
    a.add_argument('--hold',action='store_true')
    a.add_argument('--value',type=int)
    a.add_argument('--order',nargs='*',type=int)
    x=a.parse_args()
    bits={4:2,256:8}.get(x.alphabet,1)
    graph=json.loads(x.ges.read_bytes())if x.ges else read(x.n,bits=bits)
    q=x.alphabet if x.alphabet is not None else 1<<extract(graph)['bits']
    d=design(graph,q,not x.hold)
    o=x.order if x.order is not None else list(reversed(range(d['n'])))
    val=x.value if x.value is not None else q-1
    d['rows']=['event','control','stored','valid','sent']
    d['trace']=trace(graph,d['ties'][0],o,q,val,not x.hold)
    print(encode(d).decode('utf8'))
if __name__=='__main__':main()
