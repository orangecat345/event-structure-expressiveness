"""Two connected triangle-free cubic inputs, matching the number of cuts.
Independent counts use subsets of ports or an inclusion sum over pending edges.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from cubic import connected,cubic,read,input_prefix,profile,clip,front,graph,cost,fan
from pareto import by_register,need
import prefix
HERE=Path(__file__).resolve().parent
ADJ=[[7168,8232,33808,16514,8452,17410,6272,584,16912,33152,37,32833,8257,4114,296,2564],[49664,4640,33856,16464,12296,33794,140,2624,28672,131,2084,9344,274,2320,265,37]]

def graph_of(row):
    n=len(row)
    need(all(v.bit_count()==3 and not(v>>i&1) and v<1<<n for i,v in enumerate(row)),'regular')
    E=[]
    for i,j in combinations(range(n),2):
        need((row[i]>>j&1)==(row[j]>>i&1),'not symmetric')
        if row[i]>>j&1:
            need(not row[i]&row[j],'triangle')
            E.append((i,j))
    cubic(n,E)
    return E

def stats(n,E):
    counts=Counter();edges=1
    for x in range(1<<n):
        z=sum((x>>i)&(x>>j)&1 for i,j in E)
        r=n-x.bit_count()
        counts[r,z]+=1
        edges+=(r<<z)+((z<<z)//2)
    cuts=sum(q<<z for (r,z),q in counts.items())
    return cuts,edges

def subsets(n,E):
    # Number of pending edge sets with exactly the given covered vertices.
    # Process each labelled edge once. No isoperimetric or price rule here.
    d=[0]*(1<<n);d[0]=1
    for r in graph(n,E):
        for x in range(len(d)-1,-1,-1):
            if d[x]:d[x|r]+=d[x]
    need(sum(d)==1<<len(E),'pending masks')
    return sum(w<<(n-x.bit_count()) for x,w in enumerate(d))

def make():
    for i,row in enumerate(ADJ):
        z=HERE/('same'+str(i)+'.ges.json')
        need(not z.exists(),'refuse to overwrite')
        z.write_bytes((json.dumps(input_prefix(len(row),graph_of(row),113+i),indent=2)+'\n').encode())

def audit():
    out=[]
    for i,row in enumerate(ADJ):
        n=len(row);E=graph_of(row);m=len(E)
        g=json.loads((HERE/('same'+str(i)+'.ges.json')).read_bytes())
        need(g==input_prefix(n,E,113+i),'input')
        A=read(g);D=A['pairs']
        V=prefix.run(g,n-1,n//2,simulate=False)
        names=V['actions']
        pos=A['initial']+[A['post']]+A['returns']
        role=[pos.index(x)for x in names]
        need(sorted(fan(n,graph(n,D))[1])==sorted((role[i],role[j],d)for i,j,d in V['edges']),
             'different graph')
        cuts,edges=stats(n,D)
        need(cuts==subsets(n,E)==159648608 and edges==(1789825993,1789826132)[i],'graph')
        F=profile(n,D)
        need(F==[2*y-3*j for j,y in enumerate(A['wait'])],'pasts')
        W=by_register(n,graph(n,D))
        need(set(W)==set(front(n,clip(n,F))),'prices')
        need(cost(W,11)==24-i and cost(W,15)==22-i,'gap')
        need(V['reads']==129 and V['optimum']['minimum']==m*(n-1)+n//2,'weight')
        out.append(dict(actions=names,events=len(g['ebes']['events']),reads=V['reads'],
                        cuts=cuts,transitions=edges,wait=A['wait'],boundary=F,
                        frontier=[[p,s,[x[j]for j in role]]for (p,s),x in W.items()]))
    return out
if __name__=='__main__':print(json.dumps(audit(),indent=2))
