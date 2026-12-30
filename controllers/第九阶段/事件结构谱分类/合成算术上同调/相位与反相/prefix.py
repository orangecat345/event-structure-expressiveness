"""Read an unlabelled causal prefix with action identities.
The optimization consumes signed covers only. It does not look for T/F/B.
"""
from pathlib import Path
from argparse import ArgumentParser
from itertools import product
import sys,json
from phasecut import validate,select,solve,inspect,switches,bill,need,gauge
BASE=Path(__file__).resolve().parent
NINE=BASE.parents[2]
WM=NINE/'WaitMerge无模板推导'
sys.path.insert(1,str(WM))
import horizon,distances as ds

DEFAULT=BASE.parent/'循环接口/triangle.ges.json'

def recover(g):
    raw=horizon.infer(g)
    need(raw['unique'],'prefix has more than one cyclic completion')
    d=raw['distances'];E=ds.covers(d)
    need(all(w+d[j][i]==1 for i,j,w in E),'not a single raw phase per action')
    validate(len(d),E)
    return raw['names'],E

def columns(n,E):
    graph=ds.materialize(n,E)
    w=ds.recognize(graph)
    need(sorted(w['edges'])==sorted(E)and all(t==1 for t in w['capacity']),'cover changed')
    # First lift by actual moves. Only then infer the signs of essential
    # inputs from the data of one-step activation witnesses.
    seen={0:0};Q=[0];moves=0
    for z in Q:
        for j,t in enumerate(graph[seen[z]]):
            if t<0:continue
            y=z^(1<<j)
            if y not in seen:Q.append(y);seen[y]=t
            need(seen[y]==t,'aliasing phases')
            moves+=1
    need(len(seen)==2*len(graph),'period-two lift')
    wit={}
    for z,k in seen.items():
        for i,u in enumerate(graph[k]):
            if u<0:continue
            for j,v in enumerate(graph[u]):
                if v<0 or graph[k][j]>=0:continue
                # Only i changed. Target j is now enabled. Old j on
                # the two rows agrees; its requested next phase does not.
                a=z^(1<<i)
                sign=((a>>i)^(1-(a>>j&1)))&1
                if (i,j)in wit:need(wit[i,j][0]==sign,'non-unate essential input')
                else:wit[i,j]=(sign,z,a)
    need(sorted((i,j,w[0])for (i,j),w in wit.items())==sorted(E),'derived signs')
    return graph,seen,dict(cuts=len(graph),addresses=len(seen),moves=moves,
              activation=[[i,j,*wit[i,j]]for i,j,d in E])

def check_updates(E,graph,seen,x):
    tags=switches(E,x);q=sum(t<<i for i,t in enumerate(x))
    I=[[]for _ in x]
    for (i,j,_),s in zip(E,tags):I[j].append((i,s))
    need(all(I),'missing input')
    total=0
    for z,k in seen.items():
        y=z^q
        for j,t in enumerate(graph[k]):
            old=y>>j&1
            values=[(y>>i&1)^s for i,s in I[j]]
            req=values[0]if all(b==values[0]for b in values)else old
            need((req!=old)==(t>=0),'wrong permission')
            if t>=0:need(seen[(y^(1<<j))^q]==t,'wrong destination')
            total+=1
    return total

def circuits(n,E,w):
    # For unit pin costs and exactly one split receiver,
    # extract edge-disjoint odd closed trails from optimal flow.
    h,H=w['gauge'],w['receivers']
    need(len(H)==1,'one receiver')
    f=w['runs'][0]['flow']
    from phasecut import network
    N,R,V,A=network(n,E,[1]*len(E),[0]*n,H,h,[0])
    need(len(R)==2*len(E),'unexpected self loop')
    used=dict(f['positive'])
    for e in range(len(E)):
        if used.get(2*e) and used.get(2*e+1):
            del used[2*e];del used[2*e+1]
    paths=[];paid=set()
    for _ in range(f['value']):
        Q=[0];prev={0:None}
        for i in Q:
            for a in sorted(used):
                u,v,c=R[a]
                if i==u and v not in prev:
                    Q.append(v);prev[v]=a
        need(1 in prev,'path missing')
        k=1;path=[]
        while k:
            a=prev[k];u,v,c=R[a];e=a//2
            need(e not in paid and used.pop(a)==1,'used twice')
            paid.add(e)
            i,j,d=E[e];path.append((j,i,e) if a%2 else (i,j,e))
            k=u
        path.reverse()
        need(path[0][0]==path[-1][1]==H[0]and
             all(x[1]==y[0]for x,y in zip(path,path[1:]))and
             sum(E[e][2]for i,j,e in path)%2==1,'not an odd cycle')
        paths.append([e for i,j,e in path])
    return paths

def run(g,p=1,c=0,cap=1,simulate=True):
    names,E=recover(g)
    n=len(names)
    sol=solve(n,E,p,c,cap)
    need(sol['minimum']==inspect(n,E,sol['proof'],p,c)['minimum'],'proof')
    result=dict(actions=names,edges=E,external=len(E),reads=n+len(E),pin_weight=p,source_weight=c,
        optimum=sol,negative_edges=[dict(source=names[E[i][0]],target=names[E[i][1]],before=E[i][2],after=1)
                             for i in sol['solution']['negative']])
    if p==1 and c==0 and len(sol['proof']['receivers'])==1:
        result['disjoint_odd']=circuits(n,E,sol['proof'])
    if simulate:
        graph,seen,m=columns(n,E)
        m['tests']=check_updates(E,graph,seen,sol['solution']['phase'])
        result['replay']=m
    return result

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('file',nargs='?',type=Path,default=DEFAULT)
    ap.add_argument('--pin',type=int,default=1)
    ap.add_argument('--source',type=int,default=0)
    ap.add_argument('--max-split',type=int,default=1)
    ap.add_argument('--no-replay',action='store_true',help='skip finite graph materialization')
    a=ap.parse_args()
    print(json.dumps(run(json.loads(a.file.read_text(encoding='utf-8-sig')),a.pin,a.source,
                         a.max_split,not a.no_replay),indent=2))
