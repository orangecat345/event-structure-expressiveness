"""Exact rational certificate checker for context-independent lower bounds.
Generate certificates with --solve (SciPy optional). Verification needs only stdlib.
"""
from fractions import Fraction as F
from pathlib import Path
import json, sys

ROOT=Path(__file__).resolve().parent


def system(n, arcs, bad, *, metadata=False):
    """Minimize c.x subject to A.x >= rhs and x >= 0, using sparse rows."""
    assert n>=1 and all(0<=i<n and 0<=j<n for i,j in bad)
    assert all(0<=i<n and 0<=j<n for i,j,_ in arcs)
    supports=[s for s in range(1,1<<n)
              if all(not ((s>>i)&(s>>j)&1) for i,j in bad)]
    ids={s:k for k,s in enumerate(supports)}
    flow={}
    cols=len(ids)
    rows=[]
    for i in range(n):
        rows.append((1,{ids[s]:1 for s in supports if s>>i&1}))
    for key in sorted({k for i,j,k in arcs}):
        steps=[(i,j) for i,j,k in arcs if k==key]
        delta=dict(steps)
        assert len(delta)==len(steps)
        incoming={(i,t):{ids[t]:-1} for i,j in steps for t in supports if t>>j&1}
        for s in supports:
            sources=[i for i in delta if s>>i&1]
            if not sources: continue
            targets=sum(1<<j for j in {delta[i] for i in sources})
            out={ids[s]:1}
            for t in supports:
                if t & targets != targets: continue
                flow[key,s,t]=cols
                out[cols]=-1
                for i in sources: incoming[i,t][cols]=1
                cols+=1
            rows.append((0,out))
        rows.extend((0,row) for row in incoming.values())
    result=([1]*len(ids)+[0]*(cols-len(ids)),rows)
    return (*result,ids,flow) if metadata else result


def propose(cost,rows):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    i,j,v=zip(*((i,j,-v) for i,(_,row) in enumerate(rows) for j,v in row.items()))
    m=coo_matrix((v,(i,j)),shape=(len(rows),len(cost)))
    sol=linprog(cost,A_ub=m,b_ub=[-b for b,_ in rows],method='highs')
    if not sol.success: raise RuntimeError(sol.message)
    def sparse(xs):
        return [[i,str(F(float(v)).limit_denominator(100000))] for i,v in enumerate(xs) if v>1e-9]
    return {'primal':sparse(sol.x),'dual':sparse(-sol.ineqlin.marginals)}


def verify(cost,rows,proof):
    def vector(pairs,size):
        v=[F(0)]*size
        for i,x in pairs:
            if not 0<=i<size or F(x)<=0 or v[i]: raise ValueError('bad sparse entry')
            v[i]=F(x)
        return v
    x=vector(proof['primal'],len(cost))
    y=vector(proof['dual'],len(rows))
    charge=[F(0)]*len(cost)
    lower=F(0)
    for (rhs,row),price in zip(rows,y):
        if sum(x[j]*a for j,a in row.items())<rhs: raise ValueError('primal violation')
        for j,a in row.items(): charge[j]+=price*a
        lower+=price*rhs
    if any(a>c for a,c in zip(charge,cost)): raise ValueError('dual violation')
    if lower!=sum(a*c for a,c in zip(x,cost)): raise ValueError('nonzero duality gap')
    return lower


def examples():
    # 0..7 = empty, b, d, c, da, ca, cb, [cab=cba].
    bad=[(0,1),(0,2),(4,1),(4,2),(0,3),(0,6)]
    for bit in (False,True):
        arcs=[(0,1,'b'),(0,2,'d'),(0,3,'c'),(2,4,'a'),(3,5,'a'),
              (3,6,'b'),(5,7,'b_after_a' if bit else 'b'),(6,7,'a')]
        yield 'X_read' if bit else 'X', (8,arcs,bad)
    yield 'C5', (5,[],[(i,(i+1)%5) for i in range(5)])


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable Python assertions')
    generating=sys.argv[1:]==['--solve']
    path=ROOT/'certificates.json'
    proofs={} if generating else json.loads(path.read_text(encoding='utf8'))
    for name,args in examples():
        c,A=system(*args)
        if generating: proofs[name]=propose(c,A)
        print(name,'supports',sum(c),'rows',len(A),'columns',len(c),
              'exact LP value',verify(c,A,proofs[name]))
    if generating: path.write_text(json.dumps(proofs,separators=(',',':'))+'\n',encoding='utf8')
