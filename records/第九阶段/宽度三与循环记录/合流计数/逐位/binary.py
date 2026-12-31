"""Bit cells updated from the cell's own prior value and one arrival name.
We allow any set of writers up to the requested width. The two functions
below use the *minimum number of physical bit cells*, then count joint states.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from functools import lru_cache
import sys,math,argparse
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from join import need,selected
def pair_cost(n):
    return 3**(n//2)*2**(n%2)
def fresh_class(n,t):
    need(0<=2*t<=n and n>=1)
    return 2**(n-2*t)*(3**t)-2**(n-t-1)
def triples(n):
    need(n>=0)
    if n<2:return [1]*n
    p={0:0,1:2,2:1}[n%3]
    return [2]*p+[3]*((n-2*p)//3)
def budget(n,w,lamp=False):
    need(n>=1 and w>=1)
    if n==1 and not lamp:return 0,1
    if w==1:return n,2**n
    if lamp:
        if w==2:return n,pair_cost(n)
        return n,math.prod(2**(b-1)+1 for b in triples(n))
    if n==3 and w>=3:return 2,3
    t=0 if w==2 else(n-1)//2 if w==3 else n//2
    return n-1,fresh_class(n,t)
def chain(nodes):
    return [('x',a|b)for a,b in zip(nodes,nodes[1:])]
def network(n,w,lamp):
    bits=[1<<i for i in range(n)]
    if n==1 and not lamp:return []
    if w==1:return [('x',x)for x in bits]
    if lamp:
        sizes=[2]*(n//2)+[1]*(n%2)if w==2 else triples(n)
        rows=[];j=0
        for b in sizes:
            z=bits[j:j+b];j+=b
            rows.extend(chain(z))
            rows.append(('o'if b>1 else'x',sum(z)))
        return rows
    if n==3 and w>=3:return [('o',7),('x',7)]
    t=0 if w==2 else(n-1)//2 if w==3 else n//2
    pairs=[3<<(2*i)for i in range(t)]
    groups=bits[2*t:]+pairs
    return [('o',x)for x in pairs]+[('x',groups[0]|g)for g in groups[1:]]
def code(rows,x):
    return sum((int(bool(a&x))if tag=='o'else (a&x).bit_count()%2)<<i
        for i,(tag,a)in enumerate(rows))
def update(rows,v,i):
    for j,(tag,m)in enumerate(rows):
        if not(m>>i&1):continue
        if tag=='o':v|=1<<j
        else:v^=1<<j
    return v
def replay(n,w,lamp):
    r=network(n,w,lamp)
    need(all(0<m<1<<n and m.bit_count()<=w for tag,m in r))
    codes=[code(r,s)for s in range(1<<n)]
    target=budget(n,w,lamp)
    need((len(r),len(set(codes)))==target,(n,w,lamp))
    full=(1<<n)-1
    light={};fire={}
    for s,z in enumerate(codes):
        if lamp:need(light.setdefault(z,s==full)==(s==full))
        for i in selected(full^s):
            y=s|1<<i
            need(update(r,z,i)==codes[y])
            need(fire.setdefault((z,i),y==full)==(y==full))
    return dict(n=n,w=w,light=lamp,bits=target[0],states=target[1],wires=sum(m.bit_count()for _,m in r),cells=r)
def local(t):
    # For each input choose one of four Boolean update maps. The first
    # distinct value after any named subset is fixed by all permutations.
    cases=Counter()
    for g in product(range(4),repeat=t):
        state=[0]
        for z in range(1,1<<t):
            images={g[i]>>state[z^(1<<i)]&1 for i in selected(z)}
            if len(images)!=1:break
            state.append(next(iter(images)))
        else:
            mask=sum(1<<i for i in range(t)if state[1<<i])
            if not mask:kind='zero'
            elif mask.bit_count()==1:kind='single'
            elif state[mask&-mask|(mask&(mask-1))&-(mask&(mask-1))]:kind='or'
            else:kind='xor'
            need(all(q==(int(bool(z&mask))if kind=='or'else(z&mask).bit_count()%2)
                 for z,q in enumerate(state)))
            cases[kind]+=1
    need(sum(cases.values())==4**t if t==0 else sum(cases.values())>0)
    return dict(cases)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('n',type=int,nargs='?',default=6)
    a.add_argument('--width',type=int,default=3)
    a.add_argument('--lamp',action='store_true')
    x=a.parse_args();need(1<=x.n<=14)
    print(replay(x.n,x.width,x.lamp))
