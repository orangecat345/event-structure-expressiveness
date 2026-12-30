"""All nondominated unit pin/source pairs, without enumerating event histories.
Actions 0..n-1 are T, action n is F, the remaining actions are B.
The entry point takes a support mask for each B.
"""
from argparse import ArgumentParser
from itertools import product
from fractions import Fraction
from phasecut import fan,bill,need

def sizes(E,x):
    u=set();c=0
    for i,j,w in E:
        if x[i]^x[j]^w:
            c+=1;u.add(i)
    return c,len(u)

def prune(S):
    R={};low=None
    for a,b in sorted(S):
        if low is None or b<low:
            low=b;R[a,b]=S[a,b]
    return R

def brute(n,E):
    S={}
    for t in product((0,1),repeat=n-1):
        x=[0,*t];S.setdefault(sizes(E,x),x)
    return prune(S)

def by_register(n,rows):
    N,E=fan(n,rows);S={}
    full=0
    for r in rows:full|=r
    for m in range(1<<n):
        x=[(m>>i)&1 for i in range(n)]+[0]
        # With F's negative rail allowed, each B simultaneously minimizes
        # its pin count and its own negative source charge.
        y=[]
        for r in rows:
            a=(m&r).bit_count();b=r.bit_count()-a
            # A zero physical B phase costs b pins; a one costs 1+a.
            y.append(1 if not r or not a or b>1+a else 0)
        for z in (x+y,x+[0]*len(rows)):
            S.setdefault(sizes(E,z),z)
    return prune(S)

def by_return(n,rows):
    N,E=fan(n,rows);S={}
    back=[[j for j,r in enumerate(rows)if r>>i&1]for i in range(n)]
    # B uses one of two polarities, with or without its own negative rail.
    for allow in (0,1):
        for v in product(range(4)if allow else (0,2),repeat=len(rows)):
            y=[a&1 for a in v]
            if any(not r and a==0 for r,a in zip(rows,v)):continue
            x=[];free=[]
            for i,pred in enumerate(back):
                force={1-y[j]for j in pred if v[j]<2}
                if not pred and not allow:force.add(1)
                if len(force)>1:break
                x.append(next(iter(force),0))
                if not force:
                    # Pin difference from changing this T to phase one.
                    delta=int(bool(pred))+sum(2*y[j]-1 for j in pred)
                    free.append((delta,i))
            else:
                for _,i in [(0,None),*sorted(free)]:
                    if i is not None:x[i]=1
                    z=x+[0]+y
                    S.setdefault(sizes(E,z),z)
    return prune(S)

def price_range(S,p,s):
    lower=max([Fraction(0)]+[Fraction(p-a,b-s)for a,b in S if b>s])
    upper=min([Fraction(a-p,s-b)for a,b in S if b<s],default=None)
    if upper is not None and lower>upper:return None
    return [str(lower),str(upper)if upper is not None else None]

def report(n,rows,cap=None):
    need(cap is None or type(cap)is int and cap>=0,'source limit')
    f=by_register if n<=2*len(rows)else by_return
    S=f(n,rows)
    data=[dict(pins=p,sources=s,phase=x,ratio=price_range(S,p,s))for (p,s),x in S.items()]
    return dict(registers=n,supports=rows,method=f.__name__,frontier=data,limit=cap,
                choice=next((d for d in data if d['sources']<=cap),None)if cap is not None else None)

if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('n',type=int)
    a.add_argument('supports',type=lambda t:int(t,0),nargs='+')
    a.add_argument('--max-sources',type=int)
    args=a.parse_args()
    import json
    print(json.dumps(report(args.n,args.supports,args.max_sources),indent=2))
