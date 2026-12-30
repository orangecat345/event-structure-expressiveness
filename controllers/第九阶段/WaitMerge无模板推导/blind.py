"""Synthesize minimum external read sets for each action of a finite
partial deterministic transition system. No graph structure, names,
positive/negative input roles or gate types are passed to this program.
Input JSON: a nonempty integer matrix, -1 unavailable, row 0 initial.
"""
import json
import sys
from itertools import combinations


def require(test,msg):
    if not test:raise ValueError(msg)


def reduce_system(g):
    require(type(g) is list and g and type(g[0]) is list and g[0],'nonempty matrix')
    m=len(g[0])
    require(all(type(r) is list and len(r)==m and all(type(v) is int and -1<=v<len(g)
                for v in r) for r in g),'invalid matrix')
    seen={0}
    queue=[0]
    used=set()
    for u in queue:
        for i,v in enumerate(g[u]):
            if v<0:continue
            used.add(i)
            if v not in seen:
                queue.append(v)
                seen.add(v)
    require(len(seen)==len(g) and len(used)==m,'unreachable state or absent column')
    cls=[0]*len(g)
    while True:
        index={}
        ids=[]
        for r in g:
            t=tuple(cls[v] if v>=0 else -1 for v in r)
            ids.append(index.setdefault(t,len(index)))
        if cls==ids:
            return [list(row) for row in index],ids
        cls=ids


def separate(g,u,v):
    jobs=[(u,v,())]
    seen={(u,v)}
    for x,y,w in jobs:
        for a,(p,q) in enumerate(zip(g[x],g[y])):
            if (p<0)!=(q<0):return w+(a,)
            if p>=0 and (p,q) not in seen:
                jobs.append((p,q,w+(a,)))
                seen.add((p,q))
    raise AssertionError('unreduced equivalent rows')


def private_image(g,radix=2,limit=200000):
    """Map each reachable vector of local counters to its residual row."""
    require(type(radix) is int and radix>=2,'radix')
    strides=[radix**j for j in range(len(g[0]))]
    todo=[0]
    image={0:0}
    prev={0:None}
    def path(u):
        steps=[]
        while prev[u] is not None:
            u,a=prev[u]
            steps.append(a)
        return steps[::-1]
    for x in todo:
        for a,v in enumerate(g[image[x]]):
            if v<0:continue
            h=strides[a]
            y=x+h if (x//h)%radix<radix-1 else x-h*(radix-1)
            if y in image:
                if image[y]!=v:
                    return None,dict(address=y,words=[path(y),path(x)+[a]],
                                     separator=separate(g,image[y],v))
            else:
                require(len(todo)<limit,'counter image cap, no conclusion')
                prev[y]=x,a
                image[y]=v
                todo.append(y)
    return image,None


def outputs(g,image,j):
    """Exact external support, own output bit readable for free. First
    derive forced wires, then find all smallest completions by projection.
    """
    m=len(g[0])
    key=1<<j
    witnesses={}
    yes=[]
    no=[]
    for x,u in image.items():
        old=g[u][j]>=0
        (yes if old else no).append(x)
        for i,v in enumerate(g[u]):
            if i!=j and v>=0 and old!=(g[v][j]>=0):
                witnesses.setdefault(i,(x,x^(1<<i)))
    forced=sum(1<<i for i in witnesses)
    unknown=[i for i in range(m) if i!=j and i not in witnesses]
    options=[]
    for k in range(1+len(unknown)):
        for more in combinations(unknown,k):
            r=forced|sum(1<<i for i in more)
            p=r|key
            on={x&p for x in yes}
            if any(x&p in on for x in no):continue
            off={x&p for x in no}
            options.append(dict(read=[i for i in range(m) if r>>i&1],
                                on=sorted(on),off=sorted(off),
                                unspecified=(1<<(1+r.bit_count()))-len(on)-len(off)))
        if options:break
    require(options,'inconsistent table')
    return dict(column=j,required=[[i,x,y] for i,(x,y) in sorted(witnesses.items())],
                alternatives=options)


def synthesize(raw,detail=False):
    g,ids=reduce_system(raw)
    m=len(g[0])
    require(m<=20,'exact external support search capped at 20 actions')
    image,bad=private_image(g)
    ans=dict(rows=len(g),columns=m,classes=ids)
    if bad:return dict(ans,collision=bad)
    result=[outputs(g,image,j) for j in range(m)]
    # Replay every alternative of every column, including absent actions.
    for j,t in enumerate(result):
        for opt in t['alternatives']:
            reads=sum(1<<i for i in opt['read'])|1<<j
            on=set(opt['on'])
            off=set(opt['off'])
            require(not on&off,'overlap')
            for x,u in image.items():
                v=g[u][j]
                require(x&reads in (on if v>=0 else off),'decoder')
                if v>=0:require(image[x^(1<<j)]==v,'update')
    ans.update(addresses=len(image),cost=sum(len(t['alternatives'][0]['read']) for t in result),
               outputs=result)
    if detail:ans.update(transitions=g,decode=sorted(image.items()))
    return ans


if __name__=='__main__':
    try:
        json.dump(synthesize(json.load(sys.stdin),True),sys.stdout,separators=(',',':'))
    except ValueError as exc:
        raise SystemExit(str(exc))

