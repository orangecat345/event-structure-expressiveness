"""A finite prime family in which minimax vertex covers give all retained costs.

The graph describes missing conditional reads. Its edges do not affect the
prime event structure. No search over interleavings or SAT solver is needed.
"""
from collections import Counter,defaultdict,deque
from fractions import Fraction
from itertools import combinations,product
from static_net import System
from prime_grouped import dag
from lift import insert
from exposure import G,X,S,support


def Y(i,t):return ('y',i,t)
def R(i,t):return ('r',i,t)
def P(i,t):return ('p',i,t)
def C(i,t):return ('c',i,t)
def H(i,t):return ('h',i,t)


class Wires(System):
    def __init__(self,p,l,bits=None):
        if bits is None:bits=min(p,l)
        assert min(p,l,bits)>=1
        self.p,self.l,self.bits=p,l,bits
        self.q=1<<bits
        self.J=range(p)
        self.K=range(l)
        self.pairs=list(product(self.J,self.K))
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        self.events=list(G)
        self.gates=frozenset(G)
        self.s={S(j) for j in self.J if j}
        self.r={R(k,t) for k,t in product(self.K,(0,1))}
        for side,i in product((0,1),range(bits)):
            self.events.extend((H(side,i),C(side,i)))
            self.before[H(side,i)]={G[side]}
            self.before[C(side,i)]={G[side]}
            self.forbid(H(side,i),C(side,i))
            self.forbid(H(side,i),G[1-side])
        for j in self.J:
            self.events.append(X(j))
            self.before[X(j)]={G[0]}
        for choices in (self.r,self.s):
            self.events.extend(sorted(choices))
            for a,b in combinations(choices,2):self.forbid(a,b)
            for e in choices:self.before[e]=set(G)
        for k in self.K:
            self.forbid(Y(k,0),Y(k,1))
            for t in (0,1):
                self.events.extend((Y(k,t),P(k,t)))
                self.before[Y(k,t)]={G[1]}
                self.before[P(k,t)]={R(k,t)}
                self.forbid(P(k,t),Y(k,t))
        assert len(set(self.events))==len(self.events)==1+2*p+6*l+4*bits

    def select(self,F):
        j=next((s[1] for s in F&self.s),0)
        k,t=next((r[1:] for r in F&self.r),(None,None))
        return j,k,t

    def views(self,e,F,missing):
        tag,i=e[:2]
        j,k,t=self.select(F)
        g=F&self.gates
        if tag=='h':guard=g
        elif tag=='p':guard=(R(i,e[2]) in F,Y(i,e[2]) in F and X(j) not in F)
        else:guard=F
        # Phase is visible on all writes. The other views are exact.
        w=None
        if tag=='x':w=(j,k,t,i==j and Y(k,t) in F)
        elif tag=='y':
            w=(j,k,t,(i,e[2])==(k,t) and (j,i) not in missing and X(j) in F)
        elif tag=='r':
            w=(X(j) in F and Y(i,e[2]) in F,Y(i,0) in F or Y(i,1) in F)
        elif tag=='s':w=(k,t,X(i) in F and Y(k,t) in F)
        return guard,(g,k is not None,w)

    def phase(self,F):
        if not F&self.gates:return 0
        if G[1] not in F:return 1
        if G[0] not in F:return 2
        return 4 if F&self.r else 3

    @staticmethod
    def pack(F,A,fn):
        return sum((1<<i) for i,j in enumerate(sorted(A)) if fn(j) in F)

    def encode(self,F,A,B):
        phase=self.phase(F)
        a=self.pack(F,A,X)
        b=self.pack(F,B,lambda i:Y(i,1))
        if phase==0:return 0
        if phase<=2:
            c=self.pack(F,range(self.bits),lambda i:C(phase-1,i))
            return (a if phase==1 else b)*self.q+c
        if phase==3:return (a<<len(B))+b
        j,k,t=self.select(F)
        return 2*a+int(Y(k,t) in F and (k in B or X(j) in F))

    def loose(self,F,z,e):
        j,k,t=self.select(F)
        tag,i=e[:2]
        if tag=='G':return 0
        if tag=='c' and self.phase(F) in (1,2):return z|(1<<e[2])
        if tag=='r':return int(X(j) in F and Y(i,e[2]) in F)
        if k is not None:
            if tag=='s':return int(X(i) in F and Y(k,t) in F)
            if tag=='x' and i==j:return int(Y(k,t) in F)
            if tag=='y' and (i,e[2])==(k,t):return 1
        return z

def covers(p,l,edges):
    """All inclusion-minimal covers. Keep actual indices for replay."""
    for m in range(1<<p):
        A=support(m,p)
        B=frozenset(k for j,k in edges if j not in A)
        if all(any(a==j and k not in B for a,k in edges) for j in A):yield A,B


def costs(cov):
    """Pareto-minimal pairs and one cover realizing each."""
    pts={(1<<len(A),1<<len(B)):(A,B) for A,B in cov}
    return {a:pts[a] for a in sorted(pts)
            if not any(b!=a and b[0]<=a[0] and b[1]<=a[1] for b in pts)}


def retained(P,h):
    # Dynamic program on the two loads. Return h witnesses too.
    assert h>0 and P
    base={(0,0):()}
    for _ in range(h):
        nxt={(x+u,y+v):seq+((u,v),) for (x,y),seq in base.items() for u,v in P}
        base={}
        low=None
        for x,y in sorted(nxt):
            if low is None or y<low:
                base[x,y]=nxt[x,y]
                low=y
    x,y=min(base,key=lambda p:(max(p),p))
    return max(x,y),[P[i] for i in base[x,y]]


def fractional(P):
    # Minimax point on the lower convex hull. Also return a supporting
    # weight independently certifying the minimum over all columns.
    primal=[(Fraction(max(x,y)),1) for x,y in P]
    dual={Fraction(0),Fraction(1)}
    for (x,y),(u,v) in combinations(P,2):
        den=v-u+x-y
        if not den:continue
        t=Fraction(v-u,den)
        if 0<=t<=1:
            assert t*x+(1-t)*u==t*y+(1-t)*v
            primal.append((t*x+(1-t)*u,t.denominator))
        w=Fraction(v-y,den)
        if 0<=w<=1:dual.add(w)
    value,d=min(primal)
    lower,w=max((min(s*x+(1-s)*y for x,y in P),s) for s in dual)
    assert lower==value
    return value,d,w


def audit_table(N,L,missing,seq):
    offsets=[0]*5
    z={F:[] for F in L}
    phases={F:N.phase(F) for F in L}
    for A,B in seq:
        assert all(j in A or k in B for j,k in missing)
        a,b=1<<len(A),1<<len(B)
        sizes=(1,N.q*a,N.q*b,a*b,2*a)
        for F in L:
            phase=phases[F]
            code=N.encode(F,A,B)
            assert 0<=code<sizes[phase]
            z[F].append(offsets[phase]+code)
        offsets=[i+j for i,j in zip(offsets,sizes)]
    for vs in z.values():assert len(set(vs))==len(seq)
    assert max(offsets)==max(offsets[1:3])
    assert set().union(*(set(vs) for vs in z.values()))==set(range(max(offsets)))
    for e in N.events:
        g,u={},{}
        for F,out in L.items():
            if e in F:continue
            gv,uv=N.views(e,F,missing)
            for r,q in enumerate(z[F]):
                insert(g,(q,gv),e in out)
                if e in out:insert(u,(q,uv),z[F|{e}][r])
    return max(offsets)


def audit_loose(N,L):
    # A table for the fully closed menu works for every refinement.
    missing=frozenset(N.pairs)
    visited=defaultdict(set)
    todo=deque([(frozenset(),0)])
    while todo:
        F,q=todo.popleft()
        if q in visited[F]:continue
        visited[F].add(q)
        for e in L[F]:todo.append((F|{e},N.loose(F,q,e)))
    assert set(visited)==set(L)
    assert set().union(*visited.values())==set(range(N.q))
    widths=Counter(map(len,visited.values()))
    assert max(widths)==2
    for e in N.events:
        g,u={},{}
        for F,out in L.items():
            if e in F:continue
            gv,uv=N.views(e,F,missing)
            for q in visited[F]:
                insert(g,(q,gv),e in out)
                if e in out:insert(u,(q,uv),N.loose(F,q,e))
    return sorted(widths.items())


def obstruction(N,L):
    """For each edge allow all other conditional reads. Check the four
    actual suffixes used to force agreement at one endpoint."""
    def apply(F,word,E):
        keys=[]
        for e in word:
            assert e in L[F]
            keys.append((e,N.views(e,F,E)[1]))
            F=F|{e}
        return F,tuple(keys)
    nx,ny,nc=1<<N.p,1<<N.l,N.q
    def row(p,x,c):
        data=([X(j) for j in N.J if x>>j&1] if p==0 else
              [Y(k,(x>>k)&1) for k in N.K])
        return (G[p],)+tuple(C(p,i) for i in range(N.bits) if c>>i&1)+tuple(data)
    n=0
    for j,k in N.pairs:
        E={(j,k)}
        for x,y,a,b in product(range(nx),range(ny),range(nc),range(nc)):
            t=(y>>k)&1
            pick=((S(j),) if j else ())+(R(k,t),)
            u=row(0,x,a)
            v=row(1,y,b)
            X0=frozenset(u)
            Y0=frozenset(v)
            both,fy=apply(X0,v,E)
            both2,gx=apply(Y0,u,E)
            assert both==both2
            alt=u0=u1=None
            late=None
            early=None
            for z in range(nx):
                left=frozenset(row(0,z,a))
                corner,w=apply(left,v,E)
                assert w==fy
                final,after=apply(corner,pick,E)
                swapped,before=apply(left,(G[1],)+pick+v[1:],E)
                assert final==swapped
                if early is not None:assert early==before
                early=before
                if z>>j&1:
                    assert N.views(P(k,t),final,E)[0]==(True,False)
                    assert P(k,t) not in L[final] and P(k,t) not in final
                    u1=True
                else:
                    if late is not None:assert late==after
                    late=after
                    u0=True
            for z in range(ny):
                if z>>k&1==t:continue
                for c in range(nc):
                    right=frozenset(row(1,z,c))
                    corner,w=apply(right,u,E)
                    assert w==gx
                    final,after=apply(corner,pick,E)
                    assert after==late
                    assert N.views(P(k,t),final,E)[0]==(True,False)
                    assert P(k,t) in L[final]
                    alt=True
            assert alt and u0 and u1
            n+=1
    return n


def replay(p,l):
    N=Wires(p,l)
    L,st=dag(N)
    widths=audit_loose(N,L)
    tests=obstruction(N,L)
    totals=Counter()
    accounts=0
    for mask in range(1<<len(N.pairs)):
        E={a for i,a in enumerate(N.pairs) if mask>>i&1}
        P=costs(covers(p,l,E))
        value,d,_=fractional(P)
        for h in sorted({1,2,d}):
            price,seq=retained(P,h)
            assert price>=value*h
            if h==d:assert price==value*h
            assert audit_table(N,L,E,seq)==N.q*price
            if h==1:totals[N.q*price]+=1
            accounts+=1
    print('Wire DAG',p,l,len(N.events),st,'widths',widths,
          'tests',tests,'tables',accounts,'costs',sorted(totals.items()),flush=True)


def blowup(p,l,E,t):
    return {(i*t+a,j*t+b) for i,j in E for a,b in product(range(t),repeat=2)}


def census(p,l):
    cells=list(product(range(p),range(l)))
    counts=Counter()
    ratios=Counter()
    denominators=Counter()
    for mask in range(1<<len(cells)):
        E=frozenset(a for i,a in enumerate(cells) if mask>>i&1)
        P=costs(covers(p,l,E))
        single=min(map(max,P))
        v,d,w=fractional(P)
        counts[single]+=1
        ratios[v]+=1
        denominators[d]+=1
        assert v<=single<2*v
        # A negative-slope segment between powers of two has a unique
        # pair of endpoints. Check uniqueness on the supporting line.
        tight=[(a,b) for a,b in P if w*a+(1-w)*b==v]
        assert 1<=len(tight)<=2
        if p*l<=9:assert room(P)<=1<<min(p,l)
        if p==l:
            # Independent maximum-balanced-biclique computation on the
            # permitted read graph. No vertex covers are used in this step.
            s=max(h for h in range(p+1)
                  if any(E.isdisjoint(product(U,V)) for U in combinations(range(p),h)
                         for V in combinations(range(l),h)))
            assert single==1<<(p-s)
        if p*l<=9:
            assert retained(P,d)[0]==d*v
            assert all(retained(P,h)[0]>h*v for h in range(1,d))
            B=costs(covers(2*p,2*l,blowup(p,l,E,2)))
            assert min(map(max,B))==single**2
            for h in range(1,6):
                brute=min(max(sum(col) for col in zip(*seq)) for seq in product(P,repeat=h))
                assert brute==retained(P,h)[0]
    print('Wire graphs',p,l,'single/q',sorted(counts.items()),'limit/q',
          [(str(a),b) for a,b in sorted(ratios.items())],'first h',sorted(denominators.items()),
          flush=True)


def room(P):
    # Worst preselection load relative to the larger single-gate load.
    # Maximize a fraction separately on the two sides of the diagonal.
    candidates=[Fraction(min(x,y)) for x,y in P]
    for (x,y),(u,v) in combinations(P,2):
        den=v-u+x-y
        if not den:continue
        t=Fraction(v-u,den)
        if 0<=t<=1:
            candidates.append((t*x*y+(1-t)*u*v)/(t*x+(1-t)*u))
    return max(candidates)


def links(p,l,edges,weights=None):
    """Minimum cost of missing links to open at each strict bit budget.
    All weights are nonnegative. Return an actual set as well."""
    if weights is None:weights={e:1 for e in edges}
    if any(weights[e]<0 for e in edges):raise ValueError('negative wire weight')
    if p>l:
        back={(j,i):weights[i,j] for i,j in edges}
        return [(value,tuple(sorted((i,j) for j,i in chosen)))
                for value,chosen in links(l,p,set(back),back)]
    for_t=[]
    for t in range(min(p,l)+1):
        best=None
        for U in combinations(range(p),p-t):
            cols=[(sum(weights[i,j] for i in U if (i,j) in edges),j) for j in range(l)]
            sel=sorted(cols)[:l-t]
            V={j for cost,j in sel}
            move=tuple(sorted((i,j) for i,j in edges if i in U and j in V))
            item=(sum(cost for cost,j in sel),move)
            best=item if best is None else min(best,item)
        for_t.append(best)
    return for_t


def one_graph(rows,h=1,bits=None):
    if not rows or not rows[0] or not all(len(s)==len(rows[0]) and set(s)<=set('01') for s in rows):
        raise ValueError('Pass nonempty rows of equal length. A 1 means a missing link.')
    if h<=0:raise ValueError('h must be positive')
    p,l=len(rows),len(rows[0])
    E={(i,j) for i,row in enumerate(rows) for j,bit in enumerate(row) if bit=='1'}
    P=costs(covers(p,l,E))
    r=room(P)
    if bits is None:bits=min(p,l)
    if bits<1 or (1<<bits)<r:raise ValueError(f'This table requires at least two marker values and q >= {r}')
    q=1<<bits
    v,d,w=fractional(P)
    price,seq=retained(P,h)
    print('Left rows, right columns, 1 = missing. Event indices start at 0.')
    print('Markers',q,'events',1+2*p+6*l+4*bits,'preselection ratio',r)
    print('Strict codes',q*min(map(max,P)),'width-two codes',q)
    print('b = iota =',q*v,'first exact h',d,'dual left weight',w)
    print('M_h = I_h =',q*price,'at h =',h)
    for (A,B),count in Counter(seq).items():
        print('copies',count,'left',sorted(A),'right',sorted(B))
    if bits>=min(p,l):
        for t,(cost,chosen) in enumerate(links(p,l,E)):
            print('extra bits <=',t,'open',cost,'links',chosen)
    else:
        print('This smaller marker budget certifies the fixed menu. Recheck room for any new menu.')


def check_links():
    for p,l in ((2,3),(3,2),(2,2)):
        cells=list(product(range(p),range(l)))
        for mask in range(1<<len(cells)):
            E=frozenset(a for i,a in enumerate(cells) if mask>>i&1)
            for weights in ({e:1 for e in E},{(i,j):(i+1)*(j+2)%5 for i,j in E}):
                ref=[10**6]*(min(p,l)+1)
                for mask2 in range(1<<len(E)):
                    D={a for i,a in enumerate(sorted(E)) if mask2>>i&1}
                    need=min(max(len(A),len(B)) for A,B in covers(p,l,E-D))
                    for i in range(need,len(ref)):ref[i]=min(ref[i],sum(weights[e] for e in D))
                for i,(amount,chosen) in enumerate(links(p,l,E,weights)):
                    assert amount==ref[i]==sum(weights[e] for e in chosen)
                    assert min(max(len(A),len(B)) for A,B in covers(p,l,E-set(chosen)))<=i
    print('Wire menus 144 graphs, unit and nonnegative weights, all bit budgets checked')


def check_small_marker():
    N=Wires(2,2,1)
    L,st=dag(N)
    total=0
    for mask in range(1<<len(N.pairs)):
        E={a for i,a in enumerate(N.pairs) if mask>>i&1}
        P=costs(covers(2,2,E))
        if room(P)>2:continue
        for h in (1,2):
            price,seq=retained(P,h)
            assert audit_table(N,L,E,seq)==N.q*price
            total+=1
    print('Wire one marker bit',len(N.events),st,'tables',total)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    check_links()
    check_small_marker()
    for p,l in ((1,1),(1,2),(2,1),(2,2)):replay(p,l)
    for p,l in ((2,3),(3,2),(3,3),(3,4),(4,4)):census(p,l)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description='Evaluate a missing-read graph, or run the regression suite.')
    parser.add_argument('rows',nargs='*',help='binary rows, 1 = missing')
    parser.add_argument('--retain',type=int,default=1)
    parser.add_argument('--bits',type=int,help='number of marker bits on each side')
    args=parser.parse_args()
    if args.rows:one_graph(args.rows,args.retain,args.bits)
    else:check()
