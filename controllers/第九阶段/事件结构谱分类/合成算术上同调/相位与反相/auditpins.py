"""Cross-check minimizers from distinct descriptions and reject bad certificates."""
from itertools import product,combinations
from collections import Counter
from copy import deepcopy
from math import comb
from random import Random
from pathlib import Path
import json
import phasecut as P, pareto as W, pairgraph, prefix, cubic
from phasecut import need

def check_every(n,E,p,c,w=None):
    if w is None:w=P.solve(n,E,p,c,n)
    price=w['minimum']
    low=None
    for tail in product((0,1),repeat=n-1):
        x=[0,*tail]
        tags=[(d+x[i]+x[j])%2 for i,j,d in E]
        cost=sum(i*a for i,a in zip(tags,p))+sum(c[i]for i in {e[0]for e,d in zip(E,tags)if d})
        if low is None or cost<low:low=cost
    need(price==low,'enumeration mismatch')
    return w

def fans():
    count=Counter()
    for n,m in product(range(1,4),repeat=2):
        for row in product(range(1<<n),repeat=m):
            N,E=P.fan(n,row)
            p=[(5*i+2)%7 for i in range(len(E))]
            c=[(i+4)%6 for i in range(N)]
            for a,b in [([1]*len(E),[0]*N),(p,c)]:
                cert=check_every(N,E,a,b)
                need(len(cert['proof']['receivers'])==1,'receiver')
                if a!=p or b!=c:
                    cycles=prefix.circuits(N,E,cert['proof'])
                    need(len(cycles)==cert['minimum'],'dual paths')
            opt=W.brute(N,E)
            need(set(opt)==set(W.by_register(n,row))==set(W.by_return(n,row)),'Pareto')
            need(min(s for p,s in opt)==1,'one rail')
            F,st,V=prefix.columns(N,E)
            for pair,x in opt.items():
                need(W.sizes(E,x)==pair,'frontier witness')
                count['tested']+=prefix.check_updates(E,F,st,x)
            count['instances']+=1;count['frontier']+=len(opt)
            count['addresses']+=len(st);count['events']+=len(E)
            count['cuts']+=len(F)
    return dict(count)

def signed():
    stats=Counter();rng=Random(451)
    for n in range(3,8):
        for run in range(80):
            E=[(i,(i+1)%n,rng.randrange(2))for i in range(n)]
            for i in range(n):
                for j in range(n):
                    if i!=j and rng.random()<.33:E.append((i,j,rng.randrange(2)))
            p=[rng.randrange(6)for _ in E];c=[rng.randrange(10)for _ in range(n)]
            w=check_every(n,E,p,c)
            stats[len(w['proof']['receivers'])]+=1
    return dict(sorted(stats.items()))

def graphs(n):
    # Up to renaming to put the neighbours of zero at 1,2,3.
    def grow(i,deg,E):
        if i==n:
            if cubic.connected(n,E):yield sorted(E)
            return
        for extra in combinations([j for j in range(i+1,n)if deg[j]<3],3-deg[i]):
            t=deg.copy();t[i]=3
            for j in extra:t[j]+=1
            if all(3-t[j]<=n-i-2 for j in range(i+1,n)):
                yield from grow(i+1,t,E+[(i,j)for j in extra])
    return grow(1,[3,1,1,1]+[0]*(n-4),[(0,1),(0,2),(0,3)])

def regular():
    stats=Counter()
    for n in [4,6,8]:
        m=n*3//2
        for E in graphs(n):
            cubic.cubic(n,E)
            F=cubic.profile(n,E);W0={}
            for t in range(n+1):
                for S in combinations(range(n),t):
                    key=pairgraph.charge(n,E,S)
                    W0[key]=S
            W1=W.prune(W0)
            need(cubic.clip(n,F)==cubic.inverse(n,W1),'inverse')
            need(set(cubic.front(n,cubic.inverse(n,W1)))==set(W1),'forward')
            need(all(abs(F[i+1]-F[i])==1 for i in range(1,n-1)),'Lipschitz')
            need({r for r in W1 if W.price_range(W1,*r)is not None}=={(m,1),(n,n)},'line')
            stats[n]+=1
    return dict(stats)

def rejection(f):
    try:f()
    except ValueError:return True
    raise ValueError('bad certificate accepted')

def reject():
    N,E=P.fan(3,[3,3,5,5,6,6,7,7])
    cert=P.solve(N,E,2,5)['proof']
    edits=[]
    def attempt(f):
        z=deepcopy(cert);f(z);edits.append(rejection(lambda:P.inspect(N,E,z,2,5)))
    def flow(z):return z['runs'][0]['flow']
    attempt(lambda z:flow(z).update(value=0))
    attempt(lambda z:flow(z)['positive'][0].__setitem__(1,10**6))
    attempt(lambda z:flow(z)['positive'].pop())
    attempt(lambda z:flow(z)['far'].append(1))
    attempt(lambda z:flow(z)['near'].append(1))
    attempt(lambda z:z['runs'].clear())
    attempt(lambda z:z['gauge'].__setitem__(2,1-z['gauge'][2]))
    attempt(lambda z:z['runs'][0].update(assignment=[1]))
    edits.extend([rejection(lambda:P.solve(N,E,1,-1)),rejection(lambda:P.solve(N,E,1,0,0)),
                  rejection(lambda:P.solve(2,[(0,1,2)],1,1))])
    g=json.loads(prefix.DEFAULT.read_bytes())
    g['guards'][next(iter(g['guards']))]=False
    edits.append(rejection(lambda:prefix.recover(g)))
    return len(edits)

def triangle():
    g=json.loads(prefix.DEFAULT.read_bytes())
    rep=[]
    for p,c in [(1,0),(0,1),(2,5),(1,3)]:
        ans=prefix.run(g,p,c)
        need(ans['external']==29 and ans['reads']==41,'unexpected price')
        need(ans['optimum']['all_zero']['pins']==18,'initial signs')
        rep.append(ans)
    raw=rep[0]
    S=W.brute(12,raw['edges'])
    need(list(S)==[(3,3),(8,1)]and W.price_range(S,8,1)==['5/2',None],'frontier')
    need(len(rep[0]['disjoint_odd'])==3,'disjoint paths')
    need([z['optimum']['minimum']for z in rep]==[3,1,21,11],'scalar')
    return dict(proofs=rep,frontier=[[p,s,x]for (p,s),x in S.items()])

def asymptotic():
    # Pure integer sides used in the existence proof.
    need(33**16<2*32**16,'entropy estimate')
    need((769+1)**3*4<2**(769//4),'large base')
    need(771**12<2*770**12,'decreasing')
    for k in range(769,4097):
        need(7*k*(k+1)**3 + (28+3*k)*2**(k//4) < 7*k*2**(k//4),'union')
        need(k*2-2*12*32>=k,'repair')
    for a in range(6,40):
        need(2*(4*(a+1)+1)<=2**a+1,'small witness')
    return dict(entropy=[33**16,2*32**16],phase_start=769,samples=4096-769+1)

if __name__=='__main__':
    print(fans(),signed(),regular(),reject(),asymptotic())
