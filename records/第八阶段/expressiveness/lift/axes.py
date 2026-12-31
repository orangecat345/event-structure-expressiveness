"""Origin-axis tests on the eight-class relaxation of the four-event system."""
from itertools import combinations

WORDS=['','b','d','c','da','ca','cb','cab']
SUCC=[[-1,1,3,2],[-1]*4,[4,-1,-1,-1],[5,6,-1,-1],
      [-1]*4,[-1,7,-1,-1],[7,-1,-1,-1],[-1]*4]
YES=[3,0,0,0,1,0,0,0]
NO=[0,3,1,2,0,0,2,0]
X=SUCC,YES,NO,2
ZWORDS=['','b','d','da','db','dc','dab','dbc']
ZSUCC=[[-1,1,-1,2],[-1]*4,[3,4,5,-1],[-1,6,-1,-1],
       [6,-1,7,-1],[-1]*4,[-1]*4,[-1]*4]
ZY=[sum(1<<e for e,v in enumerate(row) if v>=0) for row in ZSUCC]
ZN=[sum(1<<e for e,v in enumerate(row) if v<0 and 'abcd'[e] not in h)
    for h,row in zip(ZWORDS,ZSUCC)]
Z=ZSUCC,ZY,ZN,3


def tables(spec=X):
    SUCC,YES,NO,_=spec
    t=[]
    def visit(i,used,G,U):
        if i==8:
            yield tuple(t)
            return
        keys=[(t[h],e) for h in range(i) for e,j in enumerate(SUCC[h]) if j==i]
        forced={U[k] for k in keys if k in U}
        if len(forced)>1:return
        for v in forced or range(used+1):
            a,b=G.get(v,(0,0))
            if (a&NO[i]) or (b&YES[i]):continue
            t.append(v)
            yield from visit(i+1,max(used,v+1),G|{v:(a|YES[i],b|NO[i])},U|{k:v for k in keys})
            t.pop()
    yield from visit(0,0,{},{})


def incompatible(t,x,y,dual=True,spec=X):
    """Try to identify x and y in two disjoint copies of this axis."""
    SUCC,YES,NO,_=spec
    m=max(t)+1
    a=list(range(m*(2 if dual else 1)))
    pending=[(x,y+m if dual else y)]
    while pending:
        i,j=pending.pop()
        if a[i]==a[j]:continue
        a=[a[i] if v==a[j] else v for v in a]
        permitted,denied,update={},{},{}
        for o in ([0,m] if dual else [0]):
            for h,v in enumerate(t):
                q=a[o+v]
                if permitted.get(q,0)&NO[h] or denied.get(q,0)&YES[h]:return True
                permitted[q]=permitted.get(q,0)|YES[h]
                denied[q]=denied.get(q,0)|NO[h]
                for e,k in enumerate(SUCC[h]):
                    if k<0:continue
                    b=o+t[k]
                    r=update.setdefault((q,e),b)
                    if a[r]!=a[b]:pending.append((r,b))
    return False


def mask(t,spec=X):
    v=sorted(set(t))
    bad={(i,j) for i,j in combinations(v,2) if incompatible(t,i,j,spec=spec)}
    if any(set(combinations(g,2))<=bad for g in combinations(v,spec[3]+1)):return None
    return [sum(1<<j for j in v if (min(i,j),max(i,j)) in bad) for i in v]


def survivors(spec=X):
    return [(t,m) for t in tables(spec) if (m:=mask(t,spec)) is not None]


def data(spec=X):
    rows=survivors(spec)
    lines=[str(len(rows))]
    for t,m in rows:
        lines.append(''.join(map(str,t))+' '+' '.join(map(str,[len(m)]+m)))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':print(data(),end='')
