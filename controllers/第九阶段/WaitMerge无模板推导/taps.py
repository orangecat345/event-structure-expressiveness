"""Reconstruct anonymous multisets of late-registration sets from hidden work.
No bound on the length of a scheduler run is used by the inversion.
Inputs encode observations as a list [integer_mask, maximum_hidden_count].
Run 'python -B taps.py demo' for a pair of minimal indistinguishable examples.
"""
from collections import Counter
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
from math import comb
from random import Random
from common import need,load


def masks(n,k):
    for h in range(min(k,n)+1):
        for t in combinations(range(n),h):yield sum(1<<i for i in t)


def subs(s):
    universe=s
    while True:
        yield s
        if s==0:return
        s=(s-1)&universe


def width(n,m,low=1,high=None):
    high=n if high is None else high
    need(all(type(z)==int for z in (n,m,low,high)) and
         1<=n and 1<=m and 0<=low<=high<=n,'population bounds')
    return min(n-low,high,m.bit_length())


def generate(n,rows,limit=None):
    limit=n if limit is None else limit
    return [[s,n-s.bit_count()+sum(not s&x for x in rows)] for s in masks(n,limit)]


def price_width(n,m,low=1,high=None):
    full=width(n,m,low,high)
    return full if not low else int(m>=2 and low<n)


def degrees(n,m,work,empty=0):
    # Only singleton observations, not a recovered wiring diagram.
    d=[n-1+m-work[1<<i] for i in range(n)]
    need(all(0<=v<=m for v in d),'degree range')
    external=n+m+empty+sum(max(1,v) for v in d)
    return dict(late_degrees=d,direct_returns=empty,external=external,total=external+n+1+m)


def sparse(n,m,read):
    # Split on any nonconstant coordinate. Only the smaller branch uses
    # one more sensor. Once it is known exactly, subtract it for the other.
    calls=0
    def branch(count,ask,unknown,fixed):
        nonlocal calls
        calls+=1
        need(count>0,'empty branch')
        rest=unknown
        while rest:
            i=rest&-rest
            rest^=i
            zero=ask(i)
            need(0<=zero<=count,'inconsistent split')
            if zero==count:continue
            if zero==0:
                fixed|=i
                continue
            yes=count-zero
            if zero<=yes:
                small=branch(zero,lambda s:ask(s|i),rest,fixed)
                high=fixed|i
            else:
                small=branch(yes,lambda s:ask(s)-ask(s|i),rest,fixed|i)
                high=fixed
            @lru_cache(None)
            def complement(s):
                return ask(s)-sum(not s&x for x in small)
            return small+branch(max(yes,zero),complement,rest,high)
        return [fixed]*count
    a=branch(m,read,(1<<n)-1,0)
    need(calls<=2*m-1,'broken split tree')
    return sorted(a),calls


def dense(n,m,limit,flip,read):
    # Find multiplicities by solving the triangular system for containment
    # counts from large subsets down. Complementation avoids querying
    # large masks for dense release rows.
    allones=(1<<n)-1
    hist={}
    out=[]
    for s in masks(n,limit):
        hist[s]=read(s) if flip else sum((-1)**t.bit_count()*read(t) for t in subs(s))
    for s in sorted(hist,key=int.bit_count,reverse=True):
        add=hist[s]
        need(0<=add<=m-len(out),'inconsistent restricted moments')
        if add:
            out.extend([s^allones if flip else s]*add)
            for t in subs(s):hist[t]-=add
    need(len(out)==m and not any(hist.values()),'missing rows')
    return sorted(out)


def recover(n,m,low,high,ask,method=None):
    k=width(n,m,low,high)
    used={}
    def read(s):
        if s not in used:
            need(s.bit_count()<=k,'query arity exceeded')
            work=ask(s)
            need(type(work)==int,'noninteger work')
            used[s]=work-(n-s.bit_count())
            need(0<=used[s]<=m,'out of range measurement')
        return used[s]
    need(read(0)==m,'wrong number of returns')
    nodes=0
    if method is None:
        method='split' if k==m.bit_length() else ('direct' if k==high else 'complement')
    if method=='split':
        need(k==m.bit_length(),'unavailable split budget')
        answer,nodes=sparse(n,m,read)
    else:
        need(method in ('complement','direct') and k==(high if method=='direct' else n-low),
             'wrong moment bound')
        answer=dense(n,m,k,method=='complement',read)
    need(len(answer)==m and all(low<=z.bit_count()<=high and 0<=z<1<<n for z in answer),'rank mismatch')
    need(all(sum(not z&s for z in answer)==v for s,v in used.items()),'bad reconstructed sample')
    return dict(n=n,m=m,low=low,high=high,minimum=k,used=len(used),peak=max(map(int.bit_count,used)),
        method=method,split_nodes=nodes,late=answer,
        trace=[[s,n-s.bit_count()+u] for s,u in sorted(used.items())])


def decode(obj):
    n,m,low,high=(obj[key] for key in ('n','m','low','high'))
    k=width(n,m,low,high)
    need(n<=96 and m<=100000 and sum(comb(n,i) for i in range(k+1))<=200000,
         'full table cap, no conclusion')
    measurements=obj['work']
    need(type(measurements)==list and all(type(p)==list and len(p)==2 and
        all(type(t)==int for t in p) and 0<=p[0]<1<<n for p in measurements),'invalid measurement')
    data=dict(measurements)
    need(len(data)==len(measurements),'duplicate measurement')
    need(all(s in data for s in masks(n,k)),'incomplete table')
    r=recover(n,m,low,high,data.__getitem__)
    need(all(n-s.bit_count()+sum(not s&x for x in r['late'])==v for s,v in data.items()),
         'measurements contradict the decoded structure')
    r['price_width']=price_width(n,m,low,high)
    measured=dict(generate(n,r['late'],1))
    r['reads']=degrees(n,m,measured,r['late'].count(0))
    return r


def collision(n,m,low,high):
    k=width(n,m,low,high)
    need(k>0,'interface already unique')
    sides=[[],[]]
    for v in range(1<<k):
        x=v|(((~v)&((1<<low)-1))<<k)
        sides[v.bit_count()%2].append(x)
    fill=[sides[0][0]]*(m-len(sides[0]))
    a,b=[sorted(r+fill) for r in sides]
    need(a!=b and len(a)==len(b)==m and
         all(low<=r.bit_count()<=high and r<1<<n for r in a+b),'bad paired construction')
    return a,b


def sample(n=4,m=4,low=1,high=3):
    k=width(n,m,low,high)
    a,b=collision(n,m,low,high)
    l,r=[dict(generate(n,t,k)) for t in (a,b)]
    sep=next(s for s in l if l[s]!=r[s])
    need(sep.bit_count()==k,'small witness')
    return dict(left=decode(dict(n=n,m=m,low=low,high=high,work=[[i,v] for i,v in l.items()])),
       right=decode(dict(n=n,m=m,low=low,high=high,work=[[i,v] for i,v in r.items()])),
       separator=[sep,l[sep],r[sep]])


def run():
    for s in range(256):
        need(set(subs(s))=={i for i in range(256) if not i&~s},'subset traversal')
    examples=[]
    tests=Counter()
    for n in range(1,6):
        for m in range(1,5):
            if n==5 and m==4:continue
            universe=list(range(1,1<<n))
            for x in combinations_with_replacement(universe,m):
                sizes=list(map(int.bit_count,x))
                a,b=min(sizes),max(sizes)
                k=width(n,m,a,b)
                data=dict(generate(n,x,k))
                y=recover(n,m,a,b,data.__getitem__)
                tests[y['method']]+=1
                need(tuple(y['late'])==x,'small inverse')
    for n in range(1,9):
        for low in range(n+1):
            for high in range(low,n+1):
                for m in range(1,9):
                    if width(n,m,low,high):
                        z=sample(n,m,low,high)
                        tests['paired']+=1
                        if not low:
                            need(z['left']['reads']['external']!=z['right']['reads']['external'],
                                 'empty rows must also change support cost')
                            tests['different_charge']+=1
                        if z['left']['minimum']>=3 and n<=5 and m in (4,8):examples.append(z)
                    if low and price_width(n,m,low,high):
                        x=(1<<low)-1
                        l=[x]*m
                        r=[x]*(m-1)+[x-1+(1<<low)]
                        j,k=[degrees(n,m,dict(generate(n,w,1)))['external'] for w in (l,r)]
                        need(generate(n,l,0)==generate(n,r,0) and j==k+1,'price witness')
                        tests['different_positive']+=1
    rng=Random(271823)
    large=[]
    for n,m in [(16,13),(32,15),(48,23),(64,32),(96,63)]:
        x=[rng.randrange(1,1<<n) for _ in range(m)]
        def observe(s):return n-s.bit_count()+sum(not s&r for r in x)
        h=recover(n,m,1,n,observe)
        need(h['late']==sorted(x),'sparse failed')
        h.pop('trace')
        h['full_table']=sum(comb(n,i) for i in range(h['minimum']+1))
        large.append(h)
    bad=[]
    for v in ([[0,4]],[[0,4],[0,4]],[[0,4],[1,8],[2,0]],[[0,4],[1,2],[2,2],[3,1]]):
        try:decode(dict(n=2,m=2,low=1,high=1,work=v))
        except ValueError as err:bad.append(str(err))
        else:raise ValueError('wrong measurement accepted')
    return dict(exhaustive=tests,cases=examples,example=sample(),large=large,rejected=bad)


if __name__=='__main__':
    import json,sys
    from argparse import ArgumentParser
    p=ArgumentParser(description=__doc__)
    p.add_argument('input',help='full observation table, - for stdin, or demo')
    src=p.parse_args().input
    try:
        print(json.dumps(sample() if src=='demo' else
            decode(json.load(sys.stdin) if src=='-' else load(src)),indent=2))
    except (OSError,KeyError,TypeError,ValueError) as err:
        raise SystemExit('invalid experiment or budget: '+str(err))

