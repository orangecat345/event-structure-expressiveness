"""Price-only experiments. n and m are free. For m=3 with width two the best worst case
is 2n when n>=3. With full width it is n+1, as for any m>=2 and n>=2.
"""
from basis import need,price

def pair_price(n,count):
    """m=3. U_i is the subset of return labels allowing early registration.
    After the first size-one column use it as an anchor. Two distinct pairs
    give at most one ambiguous two-score case.
    """
    a=0;b=0;single=0;rest=False;e=3;total=0
    for i in range(n):
        t=1<<i
        if rest:
            q=count(t)
        elif single:
            q=count(t)
            if not q or not count(t|single):rest=True;e=0
        elif not a:
            q=count(t)
            if q==0:rest=True;e=0
            elif q==1:single=t;e=1
            elif q==2:a=t;e=2
        elif not b:
            z=count(t|a)
            if z==2:q=2  # 2 or 3, same charge
            else:
                q=count(t)
                if not z:rest=True;e=0
                elif q==1:single=t;e=1
                else:
                    need(q==2 and z==1,'second reference')
                    b=t;e=1
        else:
            s=count(t|a);v=count(t|b)
            if s==v==1:
                q=count(t)
                if q==1:single=t
                else:need(q==2,'third color');rest=True;e=0
            else:
                x=int(s==2 or v==2)
                need(0<=s-x<=1 and 0<=v-x<=1,'bad scores')
                q=s+v-x
                if not x:rest=True;e=0
        total+=max(1,3-q)
    return n+3+total+e

def solve(n,m,read,nonempty=False,limit=None):
    need(n>=1 and m>=1,'sizes')
    cap=n if limit is None else limit
    need(1<=cap<=n,'allowed width')
    U=(1<<n)-1;probes={}
    def count(s):
        need(1<=s.bit_count()<=cap and not s&~U,'price probe exceeds budget')
        if s not in probes:
            w=read(s)
            need(type(w)is int and 0<=w-n+s.bit_count()<=m,'invalid reading')
            probes[s]=w-n+s.bit_count()
        return probes[s]
    if nonempty:
        k=0 if m==1 or n==1 else n
        p=1+2*m if n==1 else 2*n+m if m==1 else n+m+sum(max(1,m-count(1<<i)) for i in range(n))
    elif n==1:
        # e==the number of rows avoiding the only input, including all-empty case.
        k=1;t=count(1);p=1+m+t+max(1,m-t)
    elif m==1:
        k=(n+cap-1)//cap
        e=all(count(((1<<min(n,i+cap))-1)^((1<<i)-1)) for i in range(0,n,cap))
        p=2*n+m+int(e)
    elif m==2:
        need(cap>=2,'impossible below width two')
        k=n+1;extra=0;anchor=0;e=2
        for i in range(n):
            b=1<<i
            if not e or not anchor:
                t=count(b)
                if not t:extra+=1;e=0
                elif t==1 and e:e=1;anchor=b
            elif not count(anchor|b):
                e=0;extra+=int(not count(b))
        p=2*n+m+e+extra
    elif m==3 and cap==2 and n>=3:
        k=2*n;p=pair_price(n,count)
    else:
        need(cap==n,'this price-only algorithm uses one full-width test')
        k=n+1
        d=[m-count(1<<i)for i in range(n)]
        e=0 if m in d else count(U)
        p=n+m+e+sum(max(1,t)for t in d)
    need(len(probes)<=k,'cost algorithm')
    return dict(optimum=k,external=p,including_self=p+n+m+1,used=len(probes),
                peak=max([t.bit_count()for t in probes]or[0]))

def test():
    from itertools import combinations_with_replacement as tuples
    d=0;cases={}
    for n in range(1,6):
        for m in range(1,5):
            for restricted in (False,True):
                for k in (range(1,n+1) if m==1 else [1] if restricted else [min(n,2)] if m==2
                          else [2,n] if m==3 and n>2 else [n]):
                    q=0
                    for L in tuples(range(int(restricted),1<<n),m):
                        t=solve(n,m,lambda s:n-s.bit_count()+sum(not x&s for x in L),restricted,k)
                        need(price(n,L)['external']==t['external'],'price probe')
                        q=max(q,t['used']);d+=1
                    need(q==t['optimum'],'sharpness')
                    cases[f'{n}/{m}/{int(restricted)}/{k}']=q
    return dict(executions=d,cases=cases,adversary=[activation(n)for n in range(3,6)])

def activation(n):
    """Replay every possible question order through a two-way adversary.
    State is just (positive singleton set, negative singleton set, pairs).
    A 2 on a pair is forced by an earlier even path of 1s.
    """
    from itertools import combinations,combinations_with_replacement
    from collections import defaultdict
    from functools import lru_cache
    from basis import bits
    U=(1<<n)-1
    pts=list(bits(U))+[a|b for a,b in combinations(bits(U),2)]
    D=list(combinations_with_replacement(range(1<<n),3))
    bins=[]
    for t in pts:
        f=defaultdict(int)
        for j,row in enumerate(D):f[sum(not x&t for x in row)]|=1<<j
        bins.append(f)
    cost=defaultdict(int)
    for j,row in enumerate(D):cost[price(n,row)['external']]|=1<<j
    block=[cost[price(n,row)['external']] for row in D]
    @lru_cache(None)
    def valid(S,E):
        for u in range(1<<n):
            if u&~S:continue
            if all(not pts[b.bit_length()-1]&~S and
                 (u&pts[b.bit_length()-1]).bit_count()==1 or
                 bool(pts[b.bit_length()-1]&~S)for b in bits(E)):return True
        return False
    k=(1<<len(pts))-1
    root=(0,0,0,(1<<len(D))-1)
    todo=[root];seen={root}
    min_cost=None;end=0
    for S,E,used,V in todo:
        if not V&~block[(V&-V).bit_length()-1]:
            end+=1
            d=used.bit_count()
            need(d>=2*n,'short price leaf')
            min_cost=min(min_cost or d,d)
            continue
        for b in bits(k^used):
            i=b.bit_length()-1
            T=S|pts[i]if i<n else S
            F=E if i<n else E|b
            okay=valid(T,F)
            v=(2 if okay else 1) if i<n else (1 if okay else 2)
            w=V&bins[i][v]
            need(w,'inconsistent price answers')
            state=(T if okay else S,F if okay else E,used|b,w)
            if state not in seen:
                seen.add(state);todo.append(state)
    return dict(n=n,states=len(seen),leaves=end,min_questions=min_cost)
