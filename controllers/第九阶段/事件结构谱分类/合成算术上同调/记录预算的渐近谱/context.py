"""Exact universal price comparison for tagged sums of independent P(k,p).
Each nonempty task is a list of branches; a branch is a list of [k,p].
The empty branch [] denotes a unit. Repeated branches keep distinct tags.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import chain
from math import lcm,prod
from pathlib import Path
import argparse,json,sys

BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/'方形与记录'))
from square import frontier,valid,need

A,B,C,Z,Z2=(9,2),(2,2),(3,2),(8,3),(12,3)
X=[(A,)]*5+[(B,C)]
Y=[(C,)]*5+[(B,A)]

def groups(task):
    need(isinstance(task,(list,tuple)) and task,'expected a nonempty list of tagged branches')
    out=Counter()
    for row in task:
        need(isinstance(row,(list,tuple)),'branch must be a list')
        items=[]
        for factor in row:
            need(isinstance(factor,(tuple,list)) and len(factor)==2,'expected [k,p]')
            valid(*factor)
            items.append(tuple(factor))
        out[tuple(sorted(items))]+=1
    return out

def compact(paths):
    best=None
    for w,c in sorted(paths.items()):
        if best is None or c<best:
            yield w,c
            best=c

def cost(factors,width):
    """Direct joint subset DP with a width cap. Works for large context factors."""
    need(type(width)is int and width>0,'width')
    paths={1:1}
    for k,p in factors:
        valid(k,p)
        new={w:c*(k+p+1)for w,c in paths.items()}
        for w,c in paths.items():
            v=w*p
            if v<=width:new[v]=min(new.get(v,c*(p+1)),c*(p+1))
        paths=dict(compact(new))
    return min(paths.values())

def price(task,u,w):
    return sum(z*cost(a+tuple(map(tuple,u)),w)for a,z in groups(task).items())

def tables(*tasks):
    xs=[groups(x)for x in tasks]
    curves={a:frontier(a) for a in set(chain.from_iterable(xs))}
    widths=sorted({r['width']for f in curves.values()for r in f})
    def vector(a):
        f=iter(curves[a]);r=next(f,None);c=None;out=[]
        for v in widths:
            while r and r['width']<=v:
                c=r['codes'];r=next(f,None)
            out.append(c)
        return tuple(out)
    def matrix(x):
        m=Counter()
        for a,z in x.items():m[vector(a)]+=z
        return m
    return widths,*map(matrix,xs)

def score(table,f):
    return sum(z*min(c*d for c,d in zip(a,f))for a,z in table.items())

def connected(rows,f):
    ties=[]
    for a in rows:
        x=[c*d for c,d in zip(a,f)]
        m=min(x)
        ties.append({i for i,z in enumerate(x)if z==m})
    seen={0}
    while True:
        b=len(seen)
        for t in ties:
            if t&seen:seen.update(t)
        if len(seen)==b:return b==len(f)

def candidates(rows):
    """Every tree of row-minimum ties appears. Missing entries carry zero."""
    d=len(next(iter(rows)))
    ratios=[[sorted({Q(a[i],a[j])for a in rows})for j in range(d)]for i in range(d)]
    part={(Q(1),)+(Q(0),)*(d-1)}
    for _ in range(d-1):
        new=set()
        for f in part:
            for j,x in enumerate(f):
                if x:continue
                for i,y in enumerate(f):
                    if y:
                        for t in ratios[i][j]:
                            new.add(f[:j]+(y*t,)+f[j+1:])
        part=new
    return sorted(part)

def build(widths,f):
    need(len(widths)==len(f)>0 and all(v>0 for v in f),'invalid profile')
    r=2*lcm(*(v.numerator for v in f))
    w=4*lcm(*widths)**2
    u=[]
    for v,x in zip(widths,f):
        d=r/x;p=w//v
        need(d>=2 and int(d)==d and p*p>w and v*p==w,'bad implementation')
        u.append(((p+1)*(int(d)-1),p))
    return tuple(u),w,Q(prod(k+p+1 for k,p in u),r)

def realize(x,y,widths,a,b,f):
    u,w,scale=build(widths,f)
    left,right=(price(v,u,w)for v in (x,y))
    need(scale*score(a,f)==left and scale*score(b,f)==right,'failed context reconstruction')
    return dict(f=list(map(str,f)),extra=u,width=w,scale=str(scale),prices=[left,right],
                ratio=str(Q(left,right)))

def compare(x,y):
    v,a,b=tables(x,y);rows=set(a)|set(b)
    vectors=candidates(rows)
    def values():
        for f in vectors:
            if connected(rows,f):yield Q(score(a,f),score(b,f)),f
    points=list(values())
    high=max(points,key=lambda x:x[0])
    low=min(points,key=lambda x:x[0])
    return dict(widths=v,trees=len(vectors),connected=len(points),
                D=str(high[0]),reverse_D=str(1/low[0]),
                maximum=realize(x,y,v,a,b,high[1]),minimum=realize(x,y,v,a,b,low[1]))

def demo():
    return dict(exact=compare(X,Y),budgets=[[w,price(X,(),w),price(Y,(),w)]for w in [1,2,4]],
                short_tests=[dict(extra=z,width=4,prices=[price(x,[z],4)for x in (X,Y)])
                             for z in [Z,Z2]])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--compare',nargs=2,metavar=('X','Y'),type=json.loads,
                     help='two JSON arrays of branches')
    ns=cli.parse_args()
    print(json.dumps(compare(*ns.compare)if ns.compare else demo(),indent=2))
