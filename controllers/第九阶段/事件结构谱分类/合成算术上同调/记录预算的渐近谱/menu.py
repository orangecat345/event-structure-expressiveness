"""Generate a finite menu of comparison tests from the left task alone.
The dual enumeration has one coordinate per distinct left branch curve.
"""
from context import need,groups,price,tables,score,build,X,Y
from fractions import Fraction as Q
import argparse,json

def rays(rows):
    """Grow all trees where two normalized branch values share a maximizer."""
    d=len(rows)
    states={(Q(1),)+(Q(0),)*(d-1)}
    mult=[[{Q(v,u)for u,v in zip(a,b)}for b in rows]for a in rows]
    for _ in range(d-1):
        out=set()
        for x in states:
            for i,g in enumerate(x):
                if g:
                    for j,h in enumerate(x):
                        if not h:
                            for step in mult[i][j]:
                                out.add(x[:j]+(g*step,)+x[j+1:])
        states=out
    return sorted(states)

def envelope(rows,x):
    f=[];ties=[]
    for col in zip(*rows):
        s=[g/p for g,p in zip(x,col)]
        m=max(s)
        f.append(m);ties.append({i for i,h in enumerate(s)if h==m})
    reach={0}
    for _ in rows:
        for i in ties:
            if i&reach:reach.update(i)
    return tuple(f)if len(reach)==len(rows)else None

def extremal(a):
    rows=sorted(a)
    return sorted({f for x in rays(rows)if (f:=envelope(rows,x))})

def ratio(x,y):
    widths,a,b=tables(x,y)
    return max(Q(score(a,f),score(b,f))for f in extremal(a))

def menu(x):
    widths,a=tables(x)
    limit=sum(row[0]*n for row,n in a.items())
    last=[v-1 for v in widths[1:]]+[limit]
    need(limit>=widths[-1]and len(last)==len(widths),'invalid plateau')
    for f in extremal(a):
        # Keep only the rightmost position in constant intervals of f.
        pairs=[(v,c)for i,(v,c)in enumerate(zip(last,f))if i+1==len(f)or f[i+1]>c]
        u,w,scale=build(*zip(*pairs))
        base=price(x,u,w)
        need(base==scale*score(a,f),'incorrect menu price')
        yield dict(profile=list(map(str,f)),extra=u,width=w,left=base,valid_through=limit)

def compare_blind(x,read):
    trials=0
    for t in menu(x):
        y=read(t['extra'],t['width']);trials+=1
        if t['left']>y:
            return dict(le=False,test=t,right=y,trials=trials)
    return dict(le=True,trials=trials)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--task',type=json.loads)
    arg=cli.parse_args()
    print(json.dumps(list(menu(arg.task))if arg.task is not None else
           dict(tests=list(menu(X)),forward=compare_blind(X,lambda u,w:price(Y,u,w)),
                reverse=compare_blind(Y,lambda u,w:price(X,u,w))),indent=2))
