"""Change the modulus without changing the signed integral action.
Translations around positive loops give the exact integral order.
An odd negative offset may require one extra factor of two.
"""
from math import gcd,lcm
from itertools import product
from collections import Counter
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from basis import need

def mul(x,y,m=None):
    a,b=x;c,d=y
    return a*c,b+a*d if m is None else (b+a*d)%m

def inverse(x,m):
    return x[0],(-x[0]*x[1])%m

def measure(n,gens,m):
    need(m>=2 and n>=1,'scope')
    graph=[[]for _ in range(n)]
    for p,s,t in gens:
        need(len(p)==len(s)==len(t)==n and sorted(p)==list(range(n))and
             all(x in (-1,1)for x in s)and all(0<=x<m for x in t),'generator')
        for j,i in enumerate(p):
            g=s[j],t[j]
            graph[i].append((j,g));graph[j].append((i,inverse(g,m)))
    T={};parts=[];fixed=[0]*n
    for r in range(n):
        if r in T:continue
        T[r]=(1,0);Q=[r];loops=set()
        for i in Q:
            for j,g in graph[i]:
                v=mul(g,T[i],m)
                if j not in T:T[j]=v;Q.append(j)
                loops.add(mul(inverse(T[j],m),v,m))
        turn=[b for s,b in loops if s==1]
        neg=[b for s,b in loops if s==-1]
        if neg:turn.extend((b-neg[0])%m for b in neg)
        order=m//gcd(m,*turn)
        parity=bool(m%2==0 and any(b%2 for b in neg))
        fact=lcm(order,2 if parity else 1)
        count=0
        if order==1 and not parity:
            count=m if not neg else gcd(m,2)
            x=0 if not neg else (neg[0]//2 if m%2==0 else neg[0]*((m+1)//2)%m)
            for i in Q:fixed[i]=(T[i][0]*x+T[i][1])%m
        parts.append((order,fact,count))
    d=lcm(*(a for a,b,c in parts))
    e=lcm(*(b for a,b,c in parts))
    choices=1
    for a,b,c in parts:choices*=c
    if choices:
        need(all(fixed[j]==(s[j]*fixed[i]+t[j])%m for p,s,t in gens
                 for j,i in enumerate(p)),'not a solution')
    return d,e,choices,fixed if choices else None

def audit():
    results={}
    for m in range(2,13):
        stat=Counter()
        # Enumerate all two-generator subgroups of abstract signed shifts
        # on one coordinate. Keep the two signs distinct at m=2.
        D=list(product((1,-1),range(m)))
        for x,y in product(D,repeat=2):
            gens=[([0],[s],[t])for s,t in (x,y)]
            d,e,c,v=measure(1,gens,m)
            H={(1,0)};todo=[(1,0)]
            for g in todo:
                for h in (x,y):
                    z=mul(g,h,m)
                    if z not in H:todo.append(z);H.add(z)
            a=sum(s==1 for s,t in H)
            need(a==d,'rotation subgroup')
            f=[sum(all((s*z+k*t-z)%m==0 for s,t in H)for z in range(m))
                for k in range(1,m+1)]
            need(c==f[0] and e==next(k+1 for k,v in enumerate(f)if v),'fixed or order')
            # Lift d times the translation part to a genuine integer cocycle.
            t0=next((d*t%m for s,t in H if s==-1),0)
            w={g:0 if g[0]==1 else t0 for g in H}
            need(all((w[g]-d*g[1])%m==0 and
                all(w[mul(g,h,m)]==w[g]+g[0]*w[h]for h in (x,y)) for g in H),'lift')
            stat['pairs']+=1;stat['invisible']+=int(d==1<e);stat['order_loss']+=int(d!=e)
        need(bool(stat['invisible'])==(m%2==0),'parity')
        results[m]=dict(stat)
    cases=0
    for m in range(2,7):
        D=[(p,s,t)for p in [(0,1),(1,0)]for s in product((1,-1),repeat=2)
           for t in product(range(m),repeat=2)]
        V=list(product(range(m),repeat=2))
        for g in D:
            for h in D:
                d,e,c,v=measure(2,[g,h],m)
                def cnt(k):
                    return sum(all((s[j]*x[i]+k*t[j]-x[j])%m==0
                        for p,s,t in (g,h)for j,i in enumerate(p))for x in V)
                need(cnt(1)==c and next(k for k in range(1,m+1)if cnt(k))==e,'transport')
                cases+=1
    return dict(single=results,double=cases)
if __name__=='__main__':print(json.dumps(audit(),indent=2))
