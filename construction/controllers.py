"""Constructive encoders and a checker independent of the SAT encoding."""
from itertools import combinations
from collections import deque


def xor_indices(x):
    out=0
    while x:
        out ^= (x & -x).bit_length()-1
        x &= x-1
    return out


def two_banks(a,b,kind='route',ports=None):
    """a+b ports, each bank is a power of two >=2. Code layout t | y | x."""
    assert a>=2 and b>=2 and a&(a-1)==0 and b&(b-1)==0
    n=a+b
    k=n if ports is None else ports
    assert 1<=k<=n
    def row(code):
        x=code&((1<<a)-1)
        y=(code>>a)&((1<<b)-1)
        t=code>>n
        sx,sy=xor_indices(x),xor_indices(y)
        dx=(x.bit_count()&1)^t
        dy=(y.bit_count()&1)^t
        if not dx and not dy:
            axes=[sx^i for i in range(a)]+[a+(sy^i) for i in range(b)]
            return 0,[code^(1<<j) for j in axes[:k]]
        if not dy:
            return 1+sx,[code^(1<<(a+(sy^(sx&1))))]
        if not dx:
            return 1+a+sy,[code^(1<<(sx^((sy&1)^1)))]
        i=sx if (sx^sy)&1==0 else a+sy
        return k+1+(i if kind=='route' else 0),[code^(1<<n)]
    return realize(row,k,n+1,kind)


def paired(n,kind='route'):
    """Universal unit-step upper bound. Idle has x=y and t=parity(x)."""
    def row(code):
        x=code&((1<<n)-1)
        y=(code>>n)&((1<<n)-1)
        t=code>>(2*n)
        if x==y:
            return 0,[code^(1<<i) for i in range(n)]
        i=(x^y).bit_length()-1
        if (y.bit_count()&1)==t:
            return i+1,[code^(1<<(2*n))]
        return n+1+(i if kind=='route' else 0),[code^(1<<(n+i))]
    return realize(row,n,2*n+1,kind)


def realize(row,n,m,kind):
    rows={}
    todo=[0]
    while todo:
        x=todo.pop()
        if str(x) in rows:continue
        j,out=row(x)
        rows[str(x)]=[j,out]
        todo.extend(out)
    return dict(n=n,m=m,kind=kind,rows=rows,H=3,D=1,fixed=False)


def verify(c):
    """Check the entire reset-reachable controller, not a bounded trace sample."""
    n,m=c['n'],c['m']
    rows={int(x):v for x,v in c['rows'].items()}
    assert c['kind'] in ('fifo','route') and n>0 and m>0
    assert rows[0][0]==0 and len(rows)==len(c['rows'])
    ids=set()
    seen=set()
    todo=deque([0])
    peak=total=0
    while todo:
        s=todo.popleft()
        if s in seen: continue
        seen.add(s)
        j,out=rows[s]
        assert 0<=s<1<<m
        if c['fixed']: assert j not in ids
        ids.add(j)
        assert len(out)==(n if j==0 else 1)
        if j==0:
            for i,u in enumerate(out):
                p,mid=rows[u]
                assert p==i+1 and len(mid)==1
                v=mid[0]
                w,end=rows[v]
                assert w==n+1+(i if c['kind']=='route' else 0) and len(end)==1
                r=end[0]
                assert rows[r][0]==0
                ds=[(s^u).bit_count(),(u^v).bit_count(),(v^r).bit_count()]
                total=max(total,sum(ds))
                peak=max(peak,max(ds))
        todo.extend(out)
    assert seen==set(rows) and total<=c['H'] and peak<=c['D']
    return m,total,peak,len(seen)


def barrier(n,phase):
    """WaitMerge root is empty. NatSplit starts at the reachable waiting word."""
    mask=(1<<n)-1
    tag=1<<n
    wait=tag|((1<<(n//2))-1)
    def decode(x):
        if phase:
            p=x>>(n+1)
            if ((x>>n)&1)!=p:return None
            return (x&mask)^(mask if p else 0)
        return None if x==wait else x
    def step(x):
        s=decode(x)
        if s is None:return {'r':x^(tag<<1) if phase else 0}
        if s==mask:return {'f':x^tag if phase else wait}
        return {i:x^(1<<i) for i in range(n) if not (s>>i)&1}
    seen=set()
    todo=[0]
    peak=total=0
    while todo:
        x=todo.pop()
        if x in seen:continue
        seen.add(x)
        assert 0<=x<1<<(n+1+int(phase))
        s=decode(x)
        arcs=step(x)
        if s is None:
            assert set(arcs)=={'r'} and decode(arcs['r'])==0
        elif s==mask:
            assert set(arcs)=={'f'} and decode(arcs['f']) is None
            w=arcs['f']
            total=max(total,n+(w^x).bit_count()+(w^step(w)['r']).bit_count())
        else:
            assert set(arcs)=={i for i in range(n) if not s&(1<<i)}
            for i,y in arcs.items():
                assert decode(y)==s|(1<<i) and (x^y).bit_count()==1
            for i,j in combinations(arcs,2):
                assert step(arcs[i])[j]==step(arcs[j])[i]
        for y in arcs.values():
            peak=max(peak,(x^y).bit_count())
            todo.append(y)
    assert len(seen)==(2 if phase else 1)*((1<<n)+1)
    return n+1+int(phase),total,peak
