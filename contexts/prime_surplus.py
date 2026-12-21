"""A prime event structure with b < iota, using raw flags and all structural swaps."""
from collections import defaultdict
from itertools import combinations
from static_net import System, cross_check

G,O=('g',),('o',)
def a(j):return ('a',j)
def v(i):return ('v',i)


class PrimeSurplus(System):
    def __init__(self,m,l):
        assert (m+1)//2<=l<=m-2
        self.m,self.l=m,l
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        A=self.A={a(i) for i in range(m)}
        V=self.V={v(i) for i in range(m)}
        core=self.core=A|V|{G,O}
        self.events=sorted(core)
        for row in (A,V):
            for x,y in combinations(row,2):self.forbid(x,y)
        self.forbid(O,G)
        for i in range(m):
            self.before[v(i)].add(G)
            self.forbid(v(i),a(i))
        self.read={}
        def test(e,F,view):
            self.events.append(e)
            self.before[e].update(F)
            self.read[e]=view
            for t in core-F:self.forbid(t,e)
        for i in range(m):
            test(('p',i),{G,v(i)},{G})
            test(('t',i),{O,a(i)},{O})
        for j in range(l-1):test(('b',j),{G,a(j)},V|{G})
        test(('r',),{O},V)
        for x,y in combinations(self.read,2):self.forbid(x,y)
        # Use heredity for the operational semantics. The binary presentation
        # does not need redundant inherited conflicts; keep the defining pairs.
        assert all(not (self.excl[e]&self.before[e]) for e in self.events)
        for e in self.events:
            assert all(not (self.excl[t]&self.before[e]) and self.before[t]<=self.before[e]
                       for t in self.before[e])

    def views(self,e,F):
        gv=F&self.read[e] if e in self.read else F
        uv=F&self.A if e[0] in ('g','o','v') else frozenset()
        return gv,uv


def language(net):
    L={}
    def visit(h):
        F=frozenset(h)
        L[h]=net.ready(F)
        for e in L[h]:visit(h+(e,))
    visit(())
    assert max(map(len,L))==3 and set().union(*map(set,L.values()))==set(net.events)
    def compare(p,x,y):
        assert p in L[x] and p not in L[y] and p not in y
        assert net.views(p,frozenset(x))[0]==net.views(p,frozenset(y))[0]
    m,l=net.m,net.l
    anchor=[(G,v(i)) for i in range(m)]
    B=[(G,)]+[(G,a(j)) for j in range(l-1)]
    T=[(O,a(j)) for j in range(m)]
    Y=[(G,v(i),a(j)) for i in range(m) for j in range(m) if i!=j]
    for i,x in enumerate(anchor):
        for y in anchor+B+Y:
            if y!=x:compare(('p',i),x,y)
    for j,x in enumerate(B[1:]):
        for y in B:
            if x!=y:compare(('b',j),x,y)
    for j,x in enumerate(T):
        for y in T+[(O,)]:
            if x!=y:compare(('t',j),x,y)
        assert not net.views(a(j),frozenset((O,)))[1]
        for i in range(m):
            if i!=j:assert not net.views(a(j),frozenset(anchor[i]))[1]
    for y in B:compare(('r',),(O,),y)
    return L


def palette(m,l,k,keep):
    """Inputs E0, R, G0, A and partial blind maps f_j on every accepted domain."""
    if not keep:
        if k%2:return odd(m,l,k)
        assert k==2
        x=list(range(m))
        E0=list(range(m,2*m))
        A=[[x[i],E0[i]] for i in range(m)]
        R=x
        c=list(range(2*m,2*m+2*l))
        G0=c[:2]
        f=[]
        for j in range(m):
            d={x[i]:c[j] if i!=j else E0[j] for i in range(m)}
            d.update({E0[i]:c[i] for i in range(m)})
            b=(j+1)%l if j<l-1 else 0
            d.update(zip(G0,c[2*b:2*b+2]))
            f.append(d)
        return E0,R,G0,A,f
    e=((m-l-1)*k+m-2)//(m-1)
    A=[list(range(i*k,(i+1)*k)) for i in range(m)]
    E0=A[1]
    B=list(range(m*k,(m+l)*k))
    G0=B[:k]
    R=A[0][:k-e]+list(range((m+l)*k,(m+l)*k+e))
    chosen=[[]]+[B[i*(k-e):(i+1)*(k-e)] for i in range(m-1)]
    assert all(len(c)==k-e for c in chosen[1:])
    remaining=sorted(set(range((m+l)*k+e))-set(R)-set().union(*chosen))
    f=[]
    for j in range(m):
        d={}
        need=k-len(chosen[j])
        d.update(zip(R,chosen[j]+remaining[:need]))
        remaining=remaining[need:]
        for i in range(m):
            if i==j:continue
            taken={d[z] for z in A[i] if z in d}
            d.update(zip([z for z in A[i] if z not in d],sorted(set(B)-taken)))
        if j==1:d.update(zip(E0,G0))
        b=j+1 if j<l-1 else 0
        d.update(zip(G0,B[b*k:(b+1)*k]))
        f.append(d)
    return E0,R,G0,A,f


def odd(m,l,k):
    assert k%2 and m<2*l and l*k>=m*((k+1)//2)-1
    A=[list(range(i*k,(i+1)*k)) for i in range(m)]
    r=[(k+1)//2]+[k//2]*(m-1)
    B=list(range(m*k,(m+l)*k))
    G0=B[:k]
    R=[z for i in range(m) for z in A[i][:r[i]]]
    E0=sorted(set(range(m*k))-set(R))[:len(R)]
    assert len(E0)==len(R)
    f=[]
    off=0
    for j in range(m):
        reserve=B[off:off+k-r[j]]
        off+=len(reserve)
        other=sorted(set(B)-set(reserve))
        assert len(other)>=len(E0)
        d=dict(zip(E0,other))
        d.update(zip(A[j][:r[j]],E0[sum(r[:j]):]))
        for i in range(m):
            if i==j:continue
            d.update(zip(A[i][:r[i]],reserve))
            taken={d[z] for z in A[i] if z in d}
            d.update(zip([z for z in A[i] if z not in d],sorted(set(B)-taken)))
        b=j+1 if j<l-1 else 0
        d.update(zip(G0,B[b*k:(b+1)*k]))
        f.append(d)
    return E0,R,G0,A,f


def contribution(m,l,k,keep):
    if keep:return (m+l)*k+((m-l-1)*k+m-2)//(m-1)
    return (m+l)*k+int(k%2 and l*k<m*((k+1)//2)-1)


def plan(m,l,k,keep):
    if keep:return [palette(m,l,k,True)]
    if k%2 and l*k>=m*((k+1)//2)-1:return [palette(m,l,k,False)]
    return [palette(m,l,2,False)]*(k//2)+[palette(m,l,1,True)]*(k%2)


def replay(net,L,k,keep):
    m,l=net.m,net.l
    blocks=plan(m,l,k,keep)
    def z(F,b,t):
        E0,R,G0,A,f=blocks[b]
        y=next((i for i in range(m) if v(i) in F),None)
        j=next((i for i in range(m) if a(i) in F),None)
        w=A[y] if y is not None else G0 if G in F else R if O in F else E0
        code=w[t%len(w)]
        return b,code if j is None else f[j][code]
    inputs=[(b,t) for b,block in enumerate(blocks) for t in range(len(block[0]))]
    # Derive actual tables on the reachable keys. Covered guards include all disabled fresh events.
    store=set()
    guards,updates={},{}
    for h,out in L.items():
        F=frozenset(h)
        c=[z(F,b,t) for b,t in inputs]
        assert len(set(c))>=k
        if keep:assert len(c)==len(set(c))==k
        store.update(c)
        for e in net.events:
            if e in F:continue
            gv,uv=net.views(e,F)
            for cur,(b,t) in zip(c,inputs):
                assert guards.setdefault((cur,e,gv),e in out)==(e in out)
                if e in out:
                    target=z(F|{e},b,t)
                    assert updates.setdefault((cur,e,uv),target)==target
    assert len(store)==contribution(m,l,k,keep)
    return len(inputs),len(store),len(guards),len(updates)


def check():
    total=0
    for m in range(4,9):
        for l in range((m+1)//2,m-1):
            net=PrimeSurplus(m,l)
            L=language(net)
            paths,offers,marks,classes=cross_check(net,L)
            if m==4:
                print(f'Prime D(4,2): events={len(net.events)} words={len(L)} classes={classes} '
                      f'swaps={marks} processes={paths} offers={offers}')
            for keep in (True,False):
                for k in range(1,9):
                    r,n,g,u=replay(net,L,k,keep)
                    total+=1
                    if m==4 and (k,keep) in [(2,False),(3,True)]:
                        print(f'Prime D(4,2): {k=} {keep=} {r} starts {n} codes guard/update={g}/{u}')
    print(f'Prime D: {total} tables with all fresh keys and all marked swaps')


if __name__=='__main__':check()
