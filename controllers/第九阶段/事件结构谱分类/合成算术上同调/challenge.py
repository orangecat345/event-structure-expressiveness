"""Independent checks of the deterministic query bound, including a
colorability adversary. The lower-bound solver for 4 x 4 is in five.py.
"""
from functools import lru_cache
from collections import Counter
from itertools import combinations,product,combinations_with_replacement as multisets
from math import comb
from random import Random
import six
import basis
import adaptive as a
import five
from basis import bits,need,Plan

def parts(A,m):
    # Unlabelled color partitions, padded by empty classes only on output.
    l=list(bits(A))
    def rec(j,q):
        if j==len(l):
            yield tuple(q)
            return
        for b,t in enumerate(q):
            yield from rec(j+1,q[:b]+[t|l[j]]+q[b+1:])
        if len(q)<m:yield from rec(j+1,q+[l[j]])
    yield from rec(0,[])

def answer(s,P):return int(any(t&s==s for t in P))

def options(A,k,H):
    C=[t for t in H if t&A==t]
    return (P for P in parts(A,k) if not any(answer(t,P) for t in C))

def step(A,H,s,k):
    if not s&(s-1):
        if next(options(A|s,k,H),None) is not None:return A|s,H,1
        return A,H,0
    S=H|{s}
    if next(options(A,k,S),None)is None:return A,H,1
    return A,S,0

def audit_adversary(N=4):
    reports=[]
    for n in range(1,N+1):
        U=(1<<n)-1
        for k in range(1,n+1):
            todo=[(0,frozenset())]
            d={todo[0]:0};best=None;end=0
            for A,H in todo:
                P=list(options(A,k,H))
                need(P,'invalid answers')
                # Only at a unique coloring and with no further activation
                # can the algorithm possibly have learned the hidden family.
                if len(P)==1 and not any(next(options(A|b,k,H),None)is not None for b in bits(U^A)):
                    h=d[A,H]
                    end+=1
                    best=h if best is None else min(best,h)
                    need(k*A.bit_count()-comb(k,2)<=A.bit_count()+
                         sum(t&A==t for t in H),'graph')
                    need(all(sum(t&~A==b for t in H)>=k for b in bits(U^A)),'inactive')
                    continue
                for s in range(1,U+1):
                    C,F,t=step(A,H,s,k)
                    if (C,F)in d:continue
                    d[C,F]=d[A,H]+1
                    todo.append((C,F))
            need(best==five.adversary(n,k),'terminal distance')
            reports.append(dict(n=n,k=k,states=len(d),terminals=end,minimum=best))
    return reports

def force(n,m):
    A=0;H=frozenset();K=min(n,m)
    def read(s):
        nonlocal A,H
        A,H,v=step(A,H,s,K)
        return n-s.bit_count()+v
    result=a.recover(n,m,read,True)
    sol=list(options(A,K,H))
    need(len(sol)==1 and result['used']>=five.adversary(n,m),'adversary lower')
    U=(1<<n)-1
    need(result['late']==sorted([U^x for x in sol[0]]+[U]*(m-len(sol[0]))),'incorrect leaf')
    return [n,m,result['used'],result['lower'],result['upper']]

def gridcases():
    # All histories of the two-choice branch up to three responses on each
    # of the six labels: no witness, the low sign, the high sign, or both.
    tested=0;great=0
    for b,Y in [(3,1),(3,2),(4,1),(4,2),(4,3)]:
        B=(1<<b)-1
        v,w=1<<b,2<<b
        A=v|w
        S=[x for x in range(1<<b)if x.bit_count()==Y]
        for mask in range(1,1<<(2*len(S))):
            old=[q|p for i,(q,p)in enumerate(product(S,(v,w))) if mask>>i&1]
            for x in (v,w):
                for y in S:
                    C=x|y
                    seen=set()
                    def ask(i,t=False):
                        seen.add((i,t))
                        return a.dot(x if t else C,old[i])
                    R=a.coupled(A,B,Y,[v,w],old,ask)
                    need((R==C or (R is None and C not in old)) and len(seen)<=b-1,'branch')
                    tested+=1;great=max(great,len(seen))
    return dict(test=tested,max_cost=great)

def compact():
    totals={}
    for n in range(1,5):
        for m in range(1,6):
            q=0;k=0
            for L in multisets(range(1<<n),m):
                z=a.demo(n,L)
                need(z['exact'],'small parameter regime')
                q=max(q,z['used']);k+=1
            need(q==five.exact(n,m),'minimum not attained')
            totals[str((n,m))]=dict(used=q,systems=k)
    return totals

def columns(m,P):
    return [sum(1<<i for i,t in enumerate(P) if not t>>j&1)for j in range(m)]

def examples():
    ans=[]
    for m in [6,7,8,9,10,12,16]:
        n=a.estimate(7,m).get('threshold',65)
        # One D per color, n columns. Every test on a singleton answers 1.
        # The last three colors can be hit by either the exact small core
        # or a plain prefix solver.
        P=[1<<(j%m) for j in range(n)]
        T=a.demo(n,columns(m,P))
        need(T['exact'] and T['upper']==n*m-comb(m,2),'threshold failure')
        ans.append(dict(n=n,m=m,used=T['used'],opt=T['upper'],peak=T['peak']))
    return ans

def trials(repeats=50):
    r=Random(723165);Q=Counter()
    for m in range(6,16):
        for _ in range(repeats):
            n=r.randint(4,72)
            L=r.choice([[m-2],[2,3],[m//2],[2,m-2],list(range(2,m-1)),list(range(0,m+1)),[1,m-1]])
            P=[sum(1<<i for i in r.sample(range(m),r.choice(L))) for _ in range(n)]
            Q.update(a.demo(n,columns(m,P))['stats'])
    need(all(Q[k]for k in ['side','six','rook','recursive','innovations','peel']),'branch coverage')
    return dict(executions=repeats*10,counts=dict(Q))

def dense_check():
    N=0
    for n in range(1,9):
        for k in range(1,n+1):
            U=(1<<n)-1
            D=[b for b in basis.masks(n,k-1) if b.bit_count()%2!=k%2]
            extra=[b for b in basis.masks(n,k+1) if b.bit_count()==k+1][:2]
            D+=extra
            for T in list(basis.masks(n,k))[1:]+extra:
                dec=[s for s in basis.powers(T)if s.bit_count()%2!=k%2]
                inc=[s for s in basis.powers(T)if s.bit_count()%2==k%2]
                need(set(dec)<=set(D) and len(dec)==len(inc),'negative count')
                need([x for x in range(U+1) if sum(x&s==x for s in dec)!=
                    sum(x&s==x for s in inc)]==[T],'long tests')
                N+=1
    return N

def games():
    return dict(small=compact(),tree=five.tree_audit(),six=six.replay(),dense=dense_check(),exception=five.hard4(),isolated=five.local_lower(),
                graph=audit_adversary(),observations=[force(n,m) for n in range(1,8)for m in range(1,7)],
                grid=gridcases(),threshold=examples(),random=trials())
