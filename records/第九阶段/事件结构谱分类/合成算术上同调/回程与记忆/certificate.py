"""Integer proof of the 43-fold return multiplier. No optimizer required.
Coordinates are d,a,b,c. A chart fixes the surviving identity at count one.
"""
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as Q
import argparse,json
BASE=Path(__file__).resolve().parent

def need(ok,msg):
    if not ok:raise ValueError(msg)

V=list(product(range(3),repeat=4))
P=tuple(permutations((1,2,3)))
masks=tuple(h for h in (7,3,5,6)for _ in (0,1))
def blocked(x):
    h=0
    for i,b in enumerate(masks):
        if x>>i&1:h|=b
    return h
obs=list(map(blocked,range(256)))
def named(x,k):
    return sum((0 if j==0 else 3 if j==2 else 1<<(k>>i&1))<<(2*i)for i,j in enumerate(x))
def agrees(x,y):return obs[x&~y]==obs[y&~x]
def follows(x,y):return x[0]<y[0]and sum(a>b for a,b in zip(x[1:],y[1:]))>=2
def perm(x,p):return (x[0],x[p[0]],x[p[1]],x[p[2]])
def rotate(c,p):return tuple(perm(x,p)for x in c)
def orbit(c):return min(rotate(c,p)for p in P)
def name(c):return '/'.join(''.join(map(str,x))for x in c)
def parse(z):return tuple(tuple(map(int,x))for x in z.split('/'))

pairs={(x,y)for x,y in combinations(V,2)if follows(x,y)}
tri={(x,y,z)for x,y in pairs for z in V if (y,z)in pairs and (x,z)in pairs}
C=sorted({(x,)for x in V}|pairs|tri)
row={x:[c for c in C if x in c]for x in V}
def dec(x,i):
    need(x[i]>0,'invalid return')
    return x[:i]+(x[i]-1,)+x[i+1:]
def delete(c,i):return tuple(dec(x,i)for x in c if x[i])

def charts():
    tests=moves=both=0
    need((len(C),len(pairs),len(tri))==(1015,567,367),'clique list')
    for k in range(16):
        f={x:named(x,k)for x in V}
        need(len(set(f.values()))==81,'chart map')
        for x,y in combinations(V,2):
            need(agrees(f[x],f[y])==((x,y)in pairs),'common suffix')
            tests+=1
        for x in V:
            for i,t in enumerate(x):
                if not t:continue
                b=1<<(2*i+(k>>i&1))
                need(f[x]&b and f[x]^b==named(dec(x,i),k^(1<<i)),'chart return')
                moves+=1
                if t==2:
                    j=1<<(2*i+1-(k>>i&1))
                    need(f[x]^j==f[dec(x,i)],'stay in chart')
                    both+=1
    return dict(compatibility_tests=tests,changed=moves,unchanged=both)

@lru_cache(None)
def neighborhood(c,i):
    new=delete(c,i)
    need(new,'empty shift')
    return frozenset(d for d in row[new[0]]if set(new)<=set(d))

def terms(x,i,bad):
    need(x in V and (-1<=i<=3),'bad incidence')
    if i<0:
        need(not bad,'identity with exception')
        return row[x]
    need(x[i]>0 and len(bad)==len(set(bad)) and set(bad)<=set(row[x]),'bad source')
    dest=set().union(*(neighborhood(c,i)for c in bad))
    need(all(dec(x,i)in d for d in dest),'wrong target row')
    return [c for c in row[x]if c not in bad]+sorted(dest)

def data():
    return (BASE/'return43.txt').read_text('ascii').splitlines()

def audit(lines=None):
    lines=data()if lines is None else lines
    D=int(lines[0])
    total=0;weights=Counter();fixed=Counter();size=0;edges=0
    for r in lines[1:]:
        mul,v,col,*parts=r.split()
        x,=parse(v)
        i=int(col);w=int(mul)
        need(w>0,'nonpositive multiplier')
        bad=list(map(parse,parts))
        items=terms(x,i,bad)
        for p in P:
            if i<0:fixed[perm(x,p)]+=w
            for c in items:weights[rotate(c,p)]+=w
        total+=w;size+=len(parts);edges+=len(items)
    cap=6*D
    need(D>0 and total==43*D and set(weights)<=set(C) and
         all(weights[c]<=cap for c in C),'failed integer comparison')
    ties=[c for c in C if weights[c]==cap]
    regular=sorted(fixed)
    need(len(regular)==71 and len(ties)==101 and all(set(c)&set(regular)for c in ties),
         'unexpected contact list')
    need({name(orbit((x,)))for x in V if x not in fixed}=={'1012','2000','2001'},
         'irregular row')
    bill=dict(scale=D,rotated=cap,rhs=6*total,lower=43,rows=len(lines)-1,rotations=len(P),
              exceptions=size,charged=edges,contact=len(ties),regular=len(regular),
              strict=len(C)-len(ties),min_gap=min(cap-weights[c]for c in C if c not in ties),
              min_regular=min(fixed.values()),reps=sorted({name(orbit(c))for c in ties}))
    return bill,ties,regular,weights,fixed

def price(jlist,other=1):
    need(type(other)is int and other>0,'positive external price')
    need(jlist and all(type(j)is int and 0<=j<8 for j in jlist),'3-bit registration masks')
    n=other
    for m in jlist:n*=50+2*m.bit_count()
    return dict(report=jlist,external_M=other,M=n,bits=(n-1).bit_length(),
                minimum_width_at_M=None if other!=1 else 2**len(jlist))

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--copies',type=int)
    cli.add_argument('--reports',nargs='+',type=int)
    cli.add_argument('--other',type=int,default=1)
    ns=cli.parse_args()
    if ns.copies is not None and not 1<=ns.copies<=1000:cli.error('copies: 1..1000')
    if ns.reports and ns.copies:cli.error('choose a count or a list of masks')
    if ns.other<1:cli.error('expected a positive external price')
    print(json.dumps(price(ns.reports or [0]*(ns.copies or 1),ns.other)if ns.reports or ns.copies else
                     dict(bill=audit()[0],charts=charts(),example=price([0,0,0])),indent=2))
