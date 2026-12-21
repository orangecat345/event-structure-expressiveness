"""Check arbitrary 2D quotient candidates and the upper bounds on four copies."""
from itertools import product,combinations
from axes import SUCC,YES,NO


def diagram(table):
    Q=sorted(set(table.values()))
    Y={v:0 for v in Q}
    N={v:0 for v in Q}
    D={v:{} for v in Q}
    for row,q in table.items():
        for i,h in enumerate(row):
            Y[q]|=YES[h]<<(2*i)
            N[q]|=NO[h]<<(2*i)
            assert not Y[q]&N[q]
            for e,k in enumerate(SUCC[h]):
                if k<0:continue
                out=table[row[:i]+(k,)+row[i+1:]]
                assert D[q].setdefault((i,e),out)==out
    return Q,Y,N,D


def apart(machine,x,y):
    Q,Y,N,D=machine
    classes={i:i for i in product(range(2),Q)}
    pending=[((0,x),(1,y))]
    while pending:
        i,j=pending.pop()
        a,b=classes[i],classes[j]
        if a==b:continue
        classes={k:a if v==b else v for k,v in classes.items()}
        decisions={}
        for (o,h),v in classes.items():
            ans=decisions.setdefault(v,[0,0,{}])
            ans[0]|=Y[h]
            ans[1]|=N[h]
            if ans[0]&ans[1]:return True
            for t,z in D[h].items():
                f=o,z
                g=ans[2].setdefault(t,f)
                if classes[f]!=classes[g]:pending.append((f,g))
    return False


def verify_candidate(raw,reverse):
    lines=raw.splitlines()
    s=next(line.split()[-1] for line in lines if line.startswith(('CANDIDATE','WITNESS')))
    a,b=next(line.split()[1:3] for line in lines if line.startswith('axes '))
    x,y=list(map(int,a)),list(map(int,b))
    n,m=max(x)+1,max(y)+1
    items=[int(s[i:i+2]) for i in range(0,len(s),2)]
    assert len(items)==n*m
    t={(i,j):items[x[i]*m+y[j] if reverse else y[j]*n+x[i]] for i,j in product(range(8),repeat=2)}
    for z,idx in [(x,0),(y,1)]:
        u=[t[i,0] if not idx else t[0,i] for i in range(8)]
        assert all((z[i]==z[j])==(u[i]==u[j]) for i,j in combinations(range(8),2))
    machine=diagram(t)
    codes=machine[0]
    assert len(codes)==14
    edges={(i,j) for i,j in combinations(codes,2) if apart(machine,i,j)}
    clique=lambda row:all(e in edges for e in combinations(row,2))
    assert any(map(clique,combinations(codes,8))) and not any(map(clique,combinations(codes,9)))


def upper():
    # Work with every original prefix, including both orders of the square.
    tt={
        'X':{'':0,'b':1,'d':1,'c':1,'da':0,'ca':0,'cb':2,'cab':1,'cba':1,'dac':1},
        'Y':{'':0,'b':1,'a':1,'ab':1,'ac':2,'bc':2,'abc':2,'acb':2,'bca':2},
    }
    total=0
    for n in range(1,5):
        for p in range(n+1):
            kinds='X'*p+'Y'*(n-p)
            seen=set()
            G,U={},{}
            for row in product(*(tt[k] for k in kinds)):
                q=tuple(tt[k][h] for k,h in zip(kinds,row))
                seen.add(q)
                for i,(k,h) in enumerate(zip(kinds,row)):
                    for e in ('abcd' if k=='X' else 'abc'):
                        if e in h:continue
                        view='' if k=='Y' else dict(a='abcd',b='abcd',c='',d='a')[e]
                        key=(q,i,e,frozenset(h).intersection(view))
                        allowed=h+e in tt[k]
                        assert G.setdefault(key,allowed)==allowed
                        if allowed:
                            q1=q[:i]+(tt[k][h+e],)+q[i+1:]
                            assert U.setdefault((q,i,e),q1)==q1
                total+=1
            assert len(seen)==3**n
    assert tt['X']['cab']==tt['X']['cba'] and tt['Y']['abc']==tt['Y']['acb']
    print('full product upper bounds n=1..4, 14 mixtures, prefix tuples',total)
