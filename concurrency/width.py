"""Solve the two-copy record budget via action tables on reachable pairs."""
from itertools import product
words=('', 'b', 'd', 'c', 'da', 'ca', 'cb', 'cab')
def row(h):
    return {e:words.index('cab' if h+e=='cba' else h+e)
            for e in 'abcd' if h+e in words or h+e=='cba'}
def asks(h):
    return ((int(h in ('','da')), int(h in ('b','d'))),
            (int(h==''), int(h in ('b','c','cb'))))
def build(n):
    states=list(product(range(8),repeat=n))
    index={q:j for j,q in enumerate(states)}
    tests=[]; steps=[]
    for q in states:
        pos=neg=0
        edges={}
        for j,k in enumerate(q):
            for r,(p,b) in enumerate(asks(words[k])):
                pos|=p<<(2*j+r)
                neg|=b<<(2*j+r)
            for a,t in row(words[k]).items():
                edges[4*j+'abcd'.index(a)]=index[q[:j]+(t,)+q[j+1:]]
        tests.append((pos,neg));steps.append(edges)
    return states,steps,tests

def solve(n,K,width,entrance=None):
    states,steps,tests=build(n)
    visits=0
    def rec(reach,rows,U,front):
        nonlocal visits
        visits+=1
        while front:
            q,k=front.pop()
            if reach[q]>>k&1:continue
            p,b=tests[q]
            y,z=rows[k]
            if p&z or b&y or reach[q].bit_count()>=width:return
            reach[q]|=1<<k
            rows[k]=y|p,z|b
            for a,t in steps[q].items():
                if (k,a) in U:front.append((t,U[k,a]))
        pending={}
        for q,r in enumerate(reach):
            while r:
                k=(r&-r).bit_length()-1
                r&=r-1
                for a,t in steps[q].items():
                    if (k,a) not in U:pending.setdefault((k,a),set()).add(t)
        if not pending:return reach,rows,U
        best=None
        for key,T in pending.items():
            p=b=0; mask=(1<<min(K,len(rows)+1))-1
            for t in T:
                p|=tests[t][0];b|=tests[t][1]
                if reach[t].bit_count()>=width:mask&=reach[t]
            if p&b:return
            for j,(y,z) in enumerate(rows):
                if p&z or b&y:mask&=~(1<<j)
            if not mask:return
            val=mask.bit_count(),-len(T),-(p|b).bit_count(),key
            if best is None or val<best[0]:best=val,key,T,mask
        _,key,T,mask=best
        for j in range(K):
            if not mask>>j&1:continue
            ans=rec(reach[:],rows+[(0,0)]*(j==len(rows)),U|{key:j},[(t,j) for t in T])
            if ans:return ans
    # A boundary experiment may force several states to be reachable at entry.
    # All unassigned codes remain interchangeable.
    seeds=[(0,0)] if entrance is None else list(entrance)
    size=1+max(k for _,k in seeds)
    assert size<=K and {k for _,k in seeds}==set(range(size))
    ans=rec([0]*len(states),[(0,0)]*size,{},seeds)
    return bool(ans),visits,ans

if __name__=='__main__':
    for n,k,w in [(2,5,3),(3,11,7)]:
        r,t,_=solve(n,k,w)
        assert not r
        print('Independent width exclusion',n,k,w,t)
