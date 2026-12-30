"""Uniform configuration counts at the cut between two publications.
A probe keeps the number of registrations AND the identities in S.
Weights count distinct reachable sets once. No scheduler distribution.
"""
from itertools import combinations
from math import comb
from basis import bits, masks, powers, need, price, recover as tap_decode, width as tap_width

def width(n,m,low=0,high=None):
    return min(n//2,tap_width(n,m,low,n if high is None else high))

def count_log(x):
    need(type(x) is int and x>0 and x&(x-1)==0,'not an exact power of two')
    return x.bit_length()-1

def weights(n,rows):
    need(1<=n<=18 and all(type(b) is int and 0<=b<1<<n for b in rows),
         'expected one through eighteen inputs and masks')
    f=[0]*(1<<n)
    for b in rows:f[b]+=1
    for j in range(n):
        i=1<<j
        for t in range(1<<n):
            if t&i:f[t]+=f[t^i]
    return [1<<z for z in reversed(f)]

def from_counts(y,k):
    """Subset zeta transform from counts for exactly X to marked ranks."""
    n=len(y).bit_length()-1
    need(1<=n<=18 and len(y)==1<<n and 0<=k<=n,'configuration vector size')
    out={s:[0]*(n+1) for s in masks(n,k)}
    for j in range(n+1):
        a=[v if x.bit_count()==j else 0 for x,v in enumerate(y)]
        for i in range(n):
            for x in range(1<<n):
                if not x>>i&1:a[x]+=a[x|(1<<i)]
        for s in out:out[s][j]=a[s]
    return out

def measure(n,rows,k):
    return from_counts(weights(n,rows),k)

def by_unions(n,rows,k):
    """Independent expansion by the subset of pending returns."""
    need(len(rows)<=18,'too many subsets of pending returns')
    U=(1<<n)-1
    out={s:[0]*(n+1) for s in masks(n,k)}
    for r in range(1<<len(rows)):
        a=0
        for i,t in enumerate(rows):
            if r>>i&1:a|=t
        for s,v in out.items():
            if s&a:continue
            for j in range((U^(s|a)).bit_count()+1):
                v[s.bit_count()+j]+=comb((U^(s|a)).bit_count(),j)
    return out

def census_decode(n,counts,low=0,high=None):
    """No m or configuration identity of a pending return is supplied."""
    high=n if high is None else high
    need(1<=n<=16 and 0 in counts,'rank decoder needs 1..16 inputs')
    need(all(type(s) is int and 0<=s<1<<n and len(v)==n+1
            and all(type(t) is int and t>=0 for t in v)
            for s,v in counts.items()),'bad rank profile')
    m=count_log(counts[0][0])
    k=width(n,m,low,high)
    need(all(s in counts for s in masks(n,k)),'missing restricted observable')
    if k==tap_width(n,m,low,high):
        def tap(s):return n-s.bit_count()+count_log(counts[s][s.bit_count()])
        sol=tap_decode(n,m,low,high,tap)
        rows=sol['late'];route='diagonal'
    else:
        # For j>k the complement of X has at most k elements.
        U=(1<<n)-1;f=[0]*(1<<n)
        for x in range(1<<n):
            j=x.bit_count()
            y=(counts[x][j] if j<=k else
               sum((-1)**s.bit_count()*counts[s][j] for s in powers(U^x)))
            f[U^x]=count_log(y)
        for i in range(n):
            for x in range(1<<n):
                if x>>i&1:f[x]-=f[x^(1<<i)]
        need(all(v>=0 for v in f) and sum(f)==m,'Möbius coefficients')
        rows=[x for x,v in enumerate(f)for _ in range(v)];route='layers'
    need(all(low<=b.bit_count()<=high for b in rows),'rank interval')
    chk=measure(n,rows,max(s.bit_count()for s in counts))
    need(all(chk[x]==list(L) for x,L in counts.items()),'observation mismatch')
    return dict(n=n,m=m,low=low,high=high,minimum=k,route=route,late=rows,price=price(n,rows))

def collision(n,m,low=0,high=None):
    """Paired coordinates. Padding is invisible on every transversal."""
    high=n if high is None else high
    q=width(n,m,low,high)
    need(q,'unique without labels')
    if q==1:
        r=max(1,low)
        z=(1<<r)-1
        return [z]*m,[z^1^(1<<r)]*m
    d=max(q,low)
    common=((1<<(d-q))-1)<<(2*q)
    sides=[[],[]]
    for x in range(1<<q):
        t=x|(((1<<q)-1-x)<<q)|common
        sides[x.bit_count()%2].append(t)
    pad=1|(1<<q)
    for i in range(n):
        if pad.bit_count()<d:pad|=1<<i
    p=[pad]*(m-(1<<(q-1)))
    return tuple(sorted(L+p) for L in sides)

def anonymous(v):
    """Read m, the empty-row count, and the number of uncovered inputs."""
    n=len(v)-1
    profile=[sum((-1)**(j-i)*comb(j,i)*v[j] for j in range(i,n+1))for i in range(n+1)]
    m=count_log(v[0]);e=count_log(v[n])
    need(all(a>=0 for a in profile) and sum(profile)==1<<m,'negative union spectrum')
    return dict(m=m,empty=e,unused=next(i for i,w in enumerate(profile) if w),unions=profile)

def one_price(n,counts):
    z=anonymous(counts[0]);m=z['m'];e=z['empty']
    d=[m-count_log(counts[1<<i][1]) for i in range(n)]
    need(all(0<=v<=m for v in d) and d.count(0)==z['unused'],'bad singleton data')
    p=n+m+e+sum(max(1,v) for v in d)
    return dict(degrees=d,empty=e,external=p,including_self=p+n+m+1)

def price_width(n,m,low,high):
    """Minimum number of identified registrations for the total bit-read cost."""
    tap_width(n,m,low,high)
    if min(n,m)<=2 or low==high or high<=1:return 0
    if high>=3:return 1
    return int(m>=6 and (n>=4 or low==0 or m%3==0))

def price_pair(n,m,low,high):
    need(price_width(n,m,low,high)==1,'not a separating regime')
    if high>=3:
        d=max(2,low)
        shared=((1<<(d-2))-1)<<3
        pad=[shared|7]*(m-3)
        return [shared|v for v in (3,5,6)]+pad,[shared|v for v in (3,3,7)]+pad
    a=[1,2,3,4,5,6];b=[1,1,6,6,6,6]
    if n>=4 or not low:pad=[8 if n>=4 else 0]*(m-6)
    else:pad=[1,2,4]*(m//3-2)
    return a+pad,b+pad

def short_binary(m):
    """Every sequence of 1- or 2-element rows up to a first-appearance ordering.
    Repeated representatives are harmless. Never omit a choice of old identities.
    """
    def rec(n,rows):
        if len(rows)==m:
            yield n,rows
            return
        for r in (1,2):
            for old in range(r+1):
                for t in combinations(range(n),old):
                    x=sum(1<<i for i in t)|(((1<<(r-old))-1)<<n)
                    yield from rec(n+r-old,rows+[x])
    return rec(0,[])

def sizes(n,rows):
    # For m<=5: histogram by union size, calculated without a 2^n table.
    a=[0]
    for t in rows:a+=[z|t for z in a]
    f=[0]*(n+1)
    for z in a:f[n-z.bit_count()]+=1
    return tuple(f)

def small_prices():
    out={}
    for m in range(1,6):
        tests=0;known={}
        for n,L in short_binary(m):
            z=sizes(n,L)
            d=sum(t.bit_count() for t in L)
            need(known.setdefault(z,d)==d,'small aggregate has two costs')
            tests+=1
        out[m]=dict(cases=tests,histograms=len(known))
    return out

def price_only(n,profile,low,high):
    """Price from anonymous data when the theorem guarantees uniqueness.
    Assumes a promised realization, and does not recognize arbitrary profiles.
    """
    a=anonymous(profile)
    m=a['m'];e=a['empty'];f=a['unions']
    need(len(profile)==n+1 and price_width(n,m,low,high)==0,'need one identified input per test')
    def cost(total):return n+m+e+a['unused']+total
    if low==high:return cost(low*m)
    if high<=1:return cost(m-e)
    if n<=2:
        if n==1:return cost(m-e)
        t=profile[1]
        lo=(t&-t).bit_length()-1
        if (1<<lo)==t:lo-=1
        hi=count_log(t-(1<<lo))
        return cost(2*m-hi-lo)
    if m<=2:
        lengths=[n-i for i,z in enumerate(f) for _ in range(z)]
        lengths.remove(0)
        if m==2:lengths.remove(max(lengths))
        return cost(sum(lengths))
    if m-e<=5:
        # e empty rows multiply every union count by 2^e.
        for d,L in short_binary(m-e):
            if d<=n and tuple(f)==tuple(v<<e for v in sizes(n,L)):
                return cost(sum(x.bit_count() for x in L))
        raise ValueError('no realizing small profile')
    need(n==3 and not e and high==2 and m%3!=0,'unhandled regime')
    # Enumerate only candidate multisets of three singleton exponents.
    # The other sum, over pairs, must have exponent sum m+A.
    def triples(t):
        for x in range(t.bit_length()):
            for y in range(x,t.bit_length()):
                z=t-(1<<x)-(1<<y)
                if z>0 and z&(z-1)==0 and z>=1<<y:
                    yield x+y+count_log(z)
    choices=set(triples(profile[2])) & {b-m for b in triples(profile[1])}
    need(len(choices)==1,'no unique size')
    return cost(2*m-next(iter(choices)))
