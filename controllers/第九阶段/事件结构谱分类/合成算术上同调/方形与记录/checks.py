"""Cross-checks independent of the proof by saturation."""
from itertools import product,combinations
from collections import Counter
from math import prod
from copy import deepcopy
from square import need,frontier,basic,shuffles,steps
import pes,force,tiny,ladder

def brute(params):
    rows={}
    for mask in product([0,1],repeat=len(params)):
        c=prod(p+1 if m else k+p+1 for m,(k,p)in zip(mask,params))
        w=prod(p if m else 1 for m,(k,p)in zip(mask,params))
        rows[w]=min(c,rows.get(w,c))
    return [(w,v)for w,v in sorted(rows.items())if all(r>=w or c>v for r,c in rows.items())]

def dual(d):
    A=[]
    for ps in [[3,3,14],[2,7,9]]:
        r=frontier([((p+1)*(p**d-1),p)for p in ps])
        need(all(t['codes']*t['width']**d==240*126**d for t in r),'different weighted price')
        need((r[0]['width'],r[-1]['width'])==(1,126),'missing extrema')
        u=min(t['codes']for t in r if t['width']<=2)
        A.append([u,(u-1).bit_length()])
    need(A[0][0]==A[1][0]*2**d and A[0][1]-A[1][1]==d,'hard budget gap')
    return A

def test_codes(C,r):
    need(r['result']=='witness','missed controller')
    p=C['params']
    actual,shadow=r['paired_prefixes']
    def read(word):
        s=C['initial'];Z=[0]*len(p)
        for i,a in word:
            s=C['next'][s][i*5+force.ALPH.index(a)]
            k,t=p[i]
            Z[i]=steps(k,t,Z[i],a)
            need(C['out'][s]==[int(x>=k0)for x,(k0,t0)in zip(Z,p)],'wrong code')
        return s,Z
    need(read(actual)[0]==read(shadow)[0]==r['state'],'bad pair')
    codes=set();names=set()
    for e in r['different_orders']:
        a=e['orders']
        tail=[(i,g)for i,w in zip(r['active'],a)for g in w]
        s,x=read(list(actual)+tail);z,y=read(list(shadow)+tail)
        need(e['code']==s==z and s not in codes,'bad injection')
        for i,w in zip(r['active'],a):
            k,t=p[i]
            need(w in shuffles(t)and x[i]==k and y[i]==k+1+shuffles(t).index(w),'different ideals')
        codes.add(s);names.add(tuple(sorted(tail)))
    need(len(names)==1 and len(codes)==r['forced_width'],'lost orders')
    return len(codes)

def greedy():
    tests=0;orders=0
    for params in [[(2,2)],[(4,5)],[(3,2),(7,2)],[(2,2),(9,2)],[(2,3),(4,4),(5,2)]]:
        for mask in product([0,1],repeat=len(params)):
            H=[i for i,a in enumerate(mask)if a]
            C=force.build(params,H)
            r=force.witness(C,True)
            tests+=1;orders+=test_codes(C,r)
    params=[(3,2),(7,2)]
    C=force.build(params,[0,1])
    r=force.witness(C,True)
    bad=deepcopy(C)
    bad['next'][0][1]=None
    o=force.witness(bad)
    need(o['result']=='refuted','unchecked missing action')
    bad=deepcopy(C)
    for s,d in enumerate(bad['next']):
        if bad['out'][s][0]==1:d[3]=s
    o=force.witness(bad)
    need(o['result']=='refuted','unchecked swap erasure')
    return dict(controllers=tests,orders=orders,example=r,fault=o)

def core():
    acc=Counter()
    for k,p in product(range(2,15),repeat=2):
        t=basic(k,p)
        for a in ['compatible','probes','simulation_moves','orders']:acc[a]+=t[a]
        # If the cold summary differs, orient it to the pair B,A0 then tick.
        for a,b in product(range(k+p+1),repeat=2):
            if a==b or (a<k)!=(b<k)or min(a,b)>k:continue
            w=force.sync(k,p,a,b)[1]
            need(len(w+'N')<=k+2,'normalization depth')
            u=force.trace(k,p,a,w);v=force.trace(k,p,b,w)
            need(u==k and steps(k,p,u,'N')==u and (v,steps(k,p,v,'N'))==(k+1,k+2),'reflection')
    return dict(families=169,totals=dict(acc),weighted={i:dual(i)for i in (1,2,3,8,19,100)})

def exhaustive():
    N=0;entries=0
    for q in range(1,6):
        for pars in product([(2,2),(4,3),(3,2),(5,4),(9,2)],repeat=q):
            b=brute(pars);a=[(x['width'],x['codes'])for x in frontier(pars)]
            need(a==b,'frontier');N+=1;entries+=len(a)
    T=[]
    for k,p,L,cases in [(2,2,7,[(2,2,0),(3,2,1),(4,1,0),(5,1,48)]),
                 (2,3,6,[(3,3,0),(4,3,1),(5,1,0),(5,2,0)]),(3,2,6,[(3,2,1),(5,1,0)])]:
        P=pes.generate(k,p,L)
        out=[]
        for K,w,x in cases:
            t=tiny.search(P,K,w)
            need(t['counts'].get('solutions',0)==x,'controller enumeration')
            out.append(t)
        T.append(dict(k=k,p=p,depth=L,cases=out))
    return dict(unpruned=N,prices=entries,enumerations=T,
        direct=[pes.run(k,p,4,True)for k,p in product(range(2,5),range(2,6))],
        full=pes.run(2,2,12),
        bases=[ladder.ladder(p)for p in range(2,34)],
        products=[ladder.tensor(ps)for ps in ([2,3,4],[3,3,5],[7,2],[2,2,2,2,2,2])])
