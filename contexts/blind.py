"""Exact M_k and I_k on blind systems with up to three visible identities.

No numerical LP or SAT software is used in verification. Each retained-start
row is read as hexadecimal digits in length-then-lexicographic word order.
"""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,permutations
from math import ceil
from pathlib import Path
import json
import sys

from residual import BASE,conflicts,data,diamonds,populations,replay,subsets_of_marks,words
from storage import optimum

sys.path.insert(0,str(BASE/'spectrum'))
import packing,transport

CERT=Path(__file__).with_name('blind.json')
BLIND={e:'' for e in 'abc'}


def canon(L,s):
    def r(w,d):
        return ''.join(d[e] for e in w)
    def sig(p):
        d=dict(zip('abc',p))
        return (tuple(sorted(r(x,d) for x in L if not any(y!=x and y.startswith(x) for y in L))),
                tuple(sorted((r(x,d),*sorted((d[a],d[b]))) for x,a,b in s)))
    return min(sig(p) for p in permutations('abc'))


def constraints(L,s,prune):
    E,seq,_,cl=data(L,s)
    adj=conflicts(L,s,BLIND,BLIND)
    V=sorted(set(cl.values()),key=lambda x:(len(x),x))
    arcs={(cl[x],cl[x+e],e) for x in seq for e in E if x+e in L}
    V=[x for x in V if len(x)<3 or sum(y==x for _,y,_ in arcs)>1]
    if prune:
        keep={x for x,_ in adj}|{x for x in V if sum(y==x for _,y,_ in arcs)>1}
        for _ in V:
            keep|={x for x,y,_ in arcs if y in keep}
        V=[x for x in V if x in keep]
    edges=sorted((V.index(x),V.index(y),e) for x,y,e in arcs if y in V)
    bad=sorted((V.index(x),V.index(y)) for x,y in adj if x<y)
    return V,(len(V),edges,bad)


def dual(c,A,p):
    price=Fraction()
    charge=defaultdict(Fraction)
    seen=set()
    for i,v0 in p:
        v=Fraction(v0)
        assert type(i) is int and 0<=i<len(A) and i not in seen and v>0
        seen.add(i)
        h,row=A[i]
        price+=h*v
        for t,a in row.items():
            charge[t]+=a*v
    bad=[(i,v-c[i]) for i,v in charge.items() if v>c[i]]
    if bad:raise ValueError(('dual overcharge',bad[:3],len(bad)))
    return price


def entry(item):
    w=item['maximal']
    s=frozenset(map(tuple,item['marks']))
    L=words(w)
    V,args=constraints(L,s,item['prune'])
    g=item['split']
    if g is None:c,A=packing.system(*args)
    else:c,A=transport.strengthen(*args,{len(V)-1:1<<V.index(g)})
    rate=dual(c,A,item['dual'])
    assert rate==Fraction(item['rate'])
    assert len(item['rows'])==rate.denominator
    for k,rows in enumerate(item['rows'],1):
        assert len(rows)==k
        assert replay(L,s,rows,BLIND,BLIND)==ceil(rate*k)
    return (tuple(w),tuple(sorted(s))),rate


def costs(L,s):
    """One-root upper bound and a matching support clique if available."""
    M,z=optimum(L,s)
    _,seq,_,cl=data(L,s)
    assert replay(L,s,[''.join(format(z[x],'x') for x in seq)],BLIND,BLIND)==M
    adj=conflicts(L,s,BLIND,BLIND)
    ok=any(all((x,y) in adj for x,y in combinations(U,2))
           for U in combinations(sorted(set(cl.values())),M))
    return M,ok


def summary(tab):
    return ' '.join(str(k)+'='+str(tab[k]) for k in sorted(tab))


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    cert=json.loads(CERT.read_text(encoding='ascii'))
    lookup={}
    meta=Counter()
    for j,item in enumerate(cert):
        assert j==item['id']
        key,rate=entry(item)
        assert key not in lookup
        lookup[key]=rate
        meta[key]=item['name_count']
    assert len(lookup)==70
    families=populations()
    all_costs=Counter()
    max_costs={}
    unresolved=Counter()
    nr=0
    dimensions=Counter()
    for L in families['Guarded']:
        D=diamonds(L)
        for s in subsets_of_marks(D):
            M,ok=costs(L,s)
            if ok:rate=Fraction(M)
            else:
                key=canon(L,s)
                unresolved[key]+=1
                rate=lookup[key]
                assert ceil(rate)==M
            if s==D:max_costs[L]=rate
            all_costs[rate]+=1
            dimensions[rate.denominator]+=1
            nr+=1
    assert nr==2369 and len(max_costs)==1000
    assert unresolved==meta and sum(unresolved.values())==416
    print('Blind: 1953 clique witnesses, 416 additional systems in 70 orbits,',
          sum(len(x['rows']) for x in cert),'upper tables and',
          sum(len(x['dual']) for x in cert),'positive dual entries')
    print('All marked rates',summary(all_costs))
    print('Minimum attaining k',summary(dimensions))
    for family in ['PES_live','BES','EBES','DES','grow','dynamic','CDES','Guarded']:
        print(family,'maximum marks',summary(Counter(max_costs[L] for L in families[family])))


if __name__=='__main__':check()
