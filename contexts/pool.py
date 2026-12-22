"""One trigger, a set of opposite coordinates, and a one-bit parity reply."""
from itertools import product
from parity import (Parity,signal,ask,gate,local,event,bit,ordinary,verify_joint)
import prime_grouped as pg
import prime_surplus as ps
import prime_joint as pj


class Pool(Parity):
    def __init__(self,base,p,copies,n,tests):
        self.tests=tests
        edges={e:(j,next(iter(S)),a,b) for e,(t,j,S,a,b) in tests.items()}
        super().__init__(base,p,copies,n,edges)

    def attach(self):
        for t in range(self.n):
            for i in range(self.p):
                self.extra[signal(t,i)].update(signal(t,j) for j in range(self.p) if j!=i)
        for edge,(t,j,S,a,b) in self.tests.items():
            assert t in edge and 0<=j<self.p and set(S) and len(set(S))==len(S)
            assert set(S)<=set(range(self.p))
            u=sum(edge)-t
            self.extra[signal(t,j)].update(signal(u,k) for k in S)
            for k in S:
                z=ask(t,k)
                self.cross[t,k].add(signal(u,k))
                self.read.setdefault(z,set()).update(signal(u,l) for l in S if l!=k)
        for (t,k),targets in sorted(self.cross.items()):
            z=ask(t,k)
            self.events.append(z)
            self.before[z]={signal(t,i) for i in range(self.p)}
            self.read[z].update(self.gates|self.before[z])
            for c in targets:
                assert c not in self.read[z]
                self.forbid(z,c)

    def step(self,F,q,e):
        ts=tuple(sorted(h[1] for h in F if h[0]=='G'))
        if len(ts)<2:return super().step(F,q,e)
        t,j,S,_,_=self.tests[ts]
        u=sum(ts)-t
        if e==signal(t,j) or (e[0]=='d' and e[1]==u and e[2] in S):
            return sum(signal(u,k) in F or e==signal(u,k) for k in S)%2
        if e[0]=='x' and q==2:return 0
        return q


def carry(net,L):
    hits=extra=0
    def seq(t,z,name):
        out=[gate(t)]+[signal(t,i) for i in range(net.p) if bit(z,i)]
        if name is not None:
            y,v,i=name
            out.extend([local(t,y,v),event(t,y,pg.x(v,i))])
        return out
    def pair(a,b,tail):
        x,y=frozenset(a),frozenset(b)
        for e in tail:
            assert e in L[x]&L[y] and net.views(e,x)[1]==net.views(e,y)[1]
            x,y=x|{e},y|{e}
        return x,y
    masks=range(1<<net.p)
    for edge,(t,j,S,c0,c1) in net.tests.items():
        u=sum(edge)-t
        names={(c0,c1),(c1,c0)}
        for aa,bb,cc,dd in product(masks,repeat=4):
            if bit(aa,j) or not bit(bb,j):continue
            D=[k for k in S if bit(cc^dd,k)]
            if len(D)!=1 or not bit(cc,D[0]):continue
            k=D[0]
            for (i1,i2),(i3,i4) in product(names,repeat=2):
                a,b=seq(t,aa,i1),seq(t,bb,i2)
                c,d=seq(u,cc,i3),seq(u,dd,i4)
                U,V=pair(a,b,d)
                W,T=pair(a,b,c)
                W2,U2=pair(c,d,a)
                assert W==W2 and U==U2
                more=[signal(t,i) for i in range(net.p) if not bit(bb,i)]
                assert signal(t,j) not in more
                V,T=pair(V,T,more)
                z=ask(t,k)
                assert z in L[V] and z not in L[T] and z not in T
                assert net.views(z,V)[0]==net.views(z,T)[0]
                before=frozenset(b+more)
                assert z in L[before] and gate(u) in L[before|{z}]
                hits+=1
                extra+=bool(more)
    return hits,extra


def measure(B):
    L,stats=pg.dag(B)
    assert set(B.events)==set().union(*L.values())
    witnesses=carry(B,L)
    widths=ordinary(B,L)
    print('Pool: events/probes/network/witnesses/extra appends/widths',
          len(B.events),len(B.cross),stats,*witnesses,sorted(widths.items()),flush=True)
    return L,stats,widths


def sample():
    base=pg.Hyper(1,3,2,3,{(0,1,2):('W',0,((1,0),(2,0)))})
    a,b,c=(0,0,(0,0)),(1,2,(0,2)),(0,0,(0,2))
    tests={(0,1):(0,1,(0,1),a,b),(0,2):(0,0,(0,),a,c),
           (1,3):(1,1,(0,1),None,b),(2,3):(3,0,(1,),None,None)}
    B=Pool(base,2,2,4,tests)
    assert any(len(targets)>1 for targets in B.cross.values())
    measure(B)


def joint():
    A=ps.PrimeSurplus(4,2)
    L,_=pg.dag(A)
    q,z,cross,lab,count=pj.inputs(A,L)
    pat=((1,0),(2,0),(3,0))
    base=pg.Hyper(2,4,2,5,{(0,1,2,3):('W',0,pat),(1,4):lab})
    one=(0,1,lab[1])
    two=(0,1,lab[2])
    B=Pool(base,2,1,2,{(0,1):(1,0,(0,1),one,two)})
    LB,stats,widths=measure(B)
    verify_joint(A,L,q,z,cross,lab,count,B,LB,stats,widths)


def full(p):
    # For every set of differing coordinates, take one at each vertex on
    # the left. A right vertex indexes exactly this function. The collection
    # of pools there consists of the full set and p-1 singletons.
    V=list(product(range(p),repeat=p))
    tests={(t,p+i):(t,f[t],tuple(range(p)) if t==0 else (t,),None,None)
           for i,f in enumerate(V) for t in range(p)}
    nonzero=range(1,1<<p)
    def hit(test,x,y):
        t,j,S,_,_=test
        return bit(x,j) and sum(bit(y,k) for k in S)==1
    for a in product(nonzero,repeat=p):
        f=tuple((x&(-x)).bit_length()-1 for x in a)
        u=p+V.index(f)
        for y in nonzero:
            assert any(hit(tests[t,u],a[t],y) for t in range(p))
    if p==2:
        for a in product(nonzero,repeat=p+len(V)):
            assert any(hit(test,a[t],a[u]) for (t,u),test in tests.items())
    print('Pool: full bit test',p,'differences/checked local assignments',
          len(nonzero)**(p+len(V)),len(nonzero)**(p+1))
    B=Pool(pg.Hyper(0,3,2,0,{}),p,1,p+len(V),tests)
    measure(B)


def estimates():
    # At h=ceil(log_2 d) the chance of isolating one of d bits in
    # an independent 2^-h sample is at least 1/8.
    for d in range(1,257):
        b=1<<((d-1).bit_length())
        assert 8*d*(b-1)**(d-1)>=b**d
    for p in range(1,4097):
        for r in (1,2,9,1<<p):
            L=(4*p*r-1).bit_length()
            m=64*p*L*L
            assert L>=(p-1).bit_length()+1
            assert m==16*p*L*(4*L)
            # e*r * sum_{d>=1} (p*exp(-4L))^d < 1.
            assert 3*r*p+p<1<<(4*L)
    print('Pool: dyadic isolation d=1..256, blow-up parameters p=1..4096')


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    estimates()
    for p in (2,3):full(p)
    sample()
    joint()


if __name__=='__main__':check()
