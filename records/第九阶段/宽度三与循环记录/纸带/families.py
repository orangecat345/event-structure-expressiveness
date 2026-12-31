"""All sublanguages of S3. Verify the five conditions of the minimal-list
criterion by finite tests over all set partitions of each sublanguage."""
from itertools import permutations, combinations, product
from collections import Counter
from incidence import require,Study,patterns
from random import Random
def encode(w):
    return sum(1<<i for i,(a,b)in enumerate(combinations(sorted(w),2))if w.index(a)>w.index(b))
def bitpairs(A):
    return tuple((i,j,A[i]^A[j])for i,j in combinations(range(len(A)),2))
def adjacency(A):
    rows=[[]for _ in A]
    for i,j,mask in bitpairs(A):
        if mask.bit_count()==1:rows[i].append(j);rows[j].append(i)
    return rows
def reach(g,i,A,p=0):
    res={i:0}
    todo=[i]
    for u in todo:
        for v in g[u]:
            if v not in res and not(A[u]^A[v])&p:
                res[v]=res[u]+1;todo.append(v)
    return res
def partitions(n):
    # Every partition, independent of the names of its colors.
    def gen(v,k):
        if len(v)==n:yield v;return
        for i in range(k+1):yield from gen(v+(i,),max(k,i+1))
    return gen((0,),1)
def one(A):
    pairs=bitpairs(A);C=range(8)
    tests=len(A)
    g=adjacency(A)
    greedy=all(i==j or any((A[i]^A[v])&(A[i]^A[j])for v in g[i])for i in range(tests)for j in range(tests))
    gap=all(reach(g,i,A).get(j)==d.bit_count()for i,j,d in pairs)
    conn=all(j in reach(g,i,A,p)for p in C for i,j,d in pairs if not d&p)
    req=True;unique=True;checked=0
    for F in partitions(tests):
        checked+=1
        D=[d for i,j,d in pairs if F[i]!=F[j]]
        choices=[p for p in C if all(p&d for d in D)]
        piv=0
        for d in D:
            if d.bit_count()==1:piv|=d
        mins=[p for p in choices if not any(q!=p and q&p==q for q in choices)]
        common=7
        for p in choices:common&=p
        require(common==piv and (piv in choices)==(len(mins)==1))
        if max(F)<=1:req=req and piv in choices
        unique=unique and len(mins)==1
    require(req==unique==gap==conn==greedy)
    return (req,checked)
def check():
    words=list(permutations('ABC'))
    orders=list(map(encode,words))
    tally=Counter();count=0
    for p in range(1,1<<len(orders)):
        A=[v for i,v in enumerate(orders)if p>>i&1]
        good,m=one(A);tally[good]+=1;count+=m
    require(not one([0,7])[0])
    require(one(list(map(encode,['ABC','BAC','BCA','CBA'])))[0])
    # Cross-check the DP against explicit small shuffles using random transition tables.
    rng=Random(31417); runs=hist=0
    for ns in ((1,1,2),(3,2),(1,2,2),(1,1,1,2)):
        for _ in range(60):
            k=rng.randint(2,6)
            moves=[[[rng.randrange(k)for _ in range(2)]for _ in ns]for _ in range(k)]
            obs=[rng.randrange(k)for _ in range(k)]
            tapes=[[rng.randrange(2)for _ in range(t)]for t in ns]
            dp=Study(tapes,0,lambda s,i,x:moves[s][i][x],obs.__getitem__)
            truth={}
            for w in set(permutations([i for i,n in enumerate(ns)for _ in range(n)])):
                pos=[0]*len(ns);s=0
                for i in w:s=moves[s][i][tapes[i][pos[i]]];pos[i]+=1
                truth[w]=obs[s]
            answer=Counter(truth.values());pivots=set()
            for w,v in truth.items():
                for a in range(len(w)-1):
                    i,j=w[a:a+2]
                    if i<j and truth[w[:a]+(j,i)+w[a+2:]]!=v:
                        pivots.add((i,w[:a].count(i)+1,j,w[:a].count(j)+1))
            require(dp.finals==answer and dp.pivots.keys()==pivots)
            for p in pivots:dp.witness(p)
            mp=patterns(dp)
            masks=Counter()
            for w,v in truth.items():
                mask=sum(b<<k for k,b in enumerate(dp.orientation(w)))
                require(mp[mask][0]==v);masks[mask]+=1
            require({i:t[1]for i,t in mp.items()}==masks)
            hist+=len(truth);runs+=1
    return dict(s3_pass=tally[True],s3_fail=tally[False],partitions=count,dp=runs,words=hist)
if __name__=='__main__':print(check())
