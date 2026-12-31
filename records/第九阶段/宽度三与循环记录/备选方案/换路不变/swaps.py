"""All five-road libraries invariant under permutations of the five roads.
A column is one orbit of words; its cost is its number of labelled words.
Branches hit one uncovered order at a time with a first affordable orbit.
"""
from itertools import combinations, combinations_with_replacement,product,permutations
from collections import Counter
from math import factorial,prod
from pathlib import Path
from hashlib import sha256
BASE=Path(__file__).resolve().parent
E=BASE/'evidence'
def need(p,*x):
    if not p:raise ValueError(*x or ('failed symmetric library check',))
def select(v):
    while v:
        i=(v&-v).bit_length()-1
        yield i
        v&=v-1
def ordered(v):return ''.join(sorted(v))
def multiplicity(v):
    return factorial(len(v))//prod(factorial(i)for i in Counter(v).values())
letters='0123'
pairs=tuple(map(''.join,combinations(letters,2)))
seed=('00000','00013','00022','00333','11111','11123','11333','12222','22233')
def setup(n,equivariant=False):
    kinds=tuple(map(''.join,combinations_with_replacement(letters,n)))
    lookup={v:i for i,v in enumerate(kinds)}
    price=tuple(map(multiplicity,kinds))
    rows=[]
    for demand in combinations_with_replacement(pairs,n):
        if equivariant=='priority':
            acceptable={ordered(next(x for x in rule if x in d)for d in demand)for rule in permutations(letters)}
        elif equivariant:
            ds=sorted(set(demand))
            acceptable={ordered(''.join(x*demand.count(d)for x,d in zip(val,ds)))for val in product(*ds)}
        else:acceptable={ordered(v)for v in product(*demand)}
        rows.append(sum(1<<lookup[v] for v in acceptable))
    need(sum(price)==4**n)
    return kinds,price,tuple(rows)
def allsets(n,limit,stop=8_000_000,equivariant=False):
    kinds,price,rows=setup(n,equivariant)
    full=(1<<len(kinds))-1
    hits=[sum(1<<i for i,m in enumerate(rows)if m>>j&1)for j in range(len(kinds))]
    low=[sum(1<<j for j,p in enumerate(price)if p<=k)for k in range(limit+1)]
    # A fixed scan order makes the enumeration trace reproducible.
    order=sorted(range(len(rows)),key=lambda j:(rows[j].bit_count(),rows[j]))
    hist=Counter();solutions=[]
    def visit(todo,free,wallet,chosen):
        hist['nodes']+=1
        if hist['nodes']>stop:raise ValueError('work limit reached')
        if not todo:
            solutions.append(tuple(kinds[j]for j in select(chosen)))
            hist['cover']+=1;return
        free&=low[wallet]
        # Slack per unchosen orbit. Every charge to a demand is
        # debited to every still feasible orbit that can pay for it.
        slack=list(price);total=0;requires=[]
        for ix in order:
            if not todo>>ix&1:continue
            z=rows[ix]&free
            if not z:hist['empty']+=1;return
            requires.append(z)
            step=wallet+1
            for j in select(z):
                if slack[j]<step:
                    step=slack[j]
                    if not step:break
            if not step:continue
            total+=step
            if total>wallet:hist['dual']+=1;return
            for j in select(z):slack[j]-=step
        # Even if the orbit pays every charge on it, its remaining
        # cost must fit on top of the total dual lower bound.
        possible=free
        for j in select(free):
            if slack[j]+total>wallet:possible^=1<<j
        a=min((z&possible for z in requires),key=int.bit_count)
        if not a:hist['slack']+=1;return
        for j in select(a):
            possible^=1<<j
            visit(todo&~hits[j],possible,wallet-price[j],chosen|1<<j)
    visit((1<<len(rows))-1,full,limit,0)
    need(len(solutions)==len(set(solutions)))
    return sorted(solutions),dict(sorted(hist.items()))
def change(forms,p):
    return tuple(sorted(ordered(p[int(x)]for x in v)for v in forms))
def orbit(forms):return {change(forms,q)for q in permutations(letters)}
def canon(forms):return min(orbit(forms))
def expand(forms):
    words=sorted(''.join(t)for v in forms for t in set(permutations(v)))
    need(len(words)==len(set(words))==sum(map(multiplicity,forms)))
    return words
def direct(forms):
    # No orbit compression. Check all labelled demands by explicit
    # enumeration of their 32 possible witnesses.
    n=len(forms[0]);words=set(expand(forms));private=Counter()
    hist=Counter();h=sha256()
    for row in product(pairs,repeat=n):
        v=[''.join(p)for p in product(*row)if ''.join(p)in words]
        need(v,'uncovered',row)
        hist[len(v)]+=1
        if len(v)==1:private[v[0]]+=1
        h.update((','.join(row)+' '+','.join(v)+'\n').encode('ascii'))
    need(sum(hist.values())==6**n and sum(k*v for k,v in hist.items())==3**n*len(words))
    return dict(rows=len(words),cases=sum(hist.values()),min_private=min(private[w]for w in words),
                hist=sorted(hist.items()),sha256=h.hexdigest())
if __name__=='__main__':
    import sys,time
    print(direct(seed),flush=True)
    for n in map(int,sys.argv[1:]):
        start=time.monotonic()
        designs,h=allsets(n,[0,3,7,15,35,87][n])
        print(n,h,len(set(map(canon,designs))),round(time.monotonic()-start,2),flush=True)
        if n==5:
            need(seed in designs)
            for v in sorted(set(map(canon,designs)))[:15]:print(' '.join(v))
