"""Validate local premises and exercise every abstract 3-bit response map."""
from itertools import product
from fixed_weight import Both,run
from exposure import G,C,H,X,Y,S,R,P
from local_probes import Local,pr,pg,head
from static_net import g,p,four


def scheme(B,lh,rh,test,left,right,phantom,finishL,finishR,asked):
    """left = two successive head stages. phantom mimics the later one.
    right[z] has two stages, with the same head answers for either z.
    finishL[z],finishR produce the same terminal configuration at z.
    """
    def arrive(trace):return run(B,frozenset(),trace)[0]
    def read(v,F):
        assert v not in F
        return B.views(v,F)[0],int(v in B.ready(F))
    def path(F,tail):
        return run(B,F,tail)
    def stages(cases,e):
        vals=[read(e,arrive(t)) for row in cases for t in row]
        assert len({gv for gv,b in vals})==1
        assert all(b==1-i%2 for i,(_,b) in enumerate(vals))
        keys=[]
        for a,b in cases:
            assert b[:len(a)]==a
            keys.append(path(arrive(a),b[len(a):])[1])
        # Preparing c or e may use different write keys. The right head
        # forces the same bit after either preparation, before finishR.
        assert len(keys)==len(cases)
    stages([left],lh)
    stages(right,rh)
    fake=arrive(phantom)
    A=arrive(left[1])
    assert read(lh,A)==read(lh,fake)
    keys=[]
    for z in (0,1):
        q,k=path(A,finishL[z])
        f,k2=path(fake,finishL[z])
        r,k3=path(arrive(right[z][1]),finishR)
        assert k==k2 and read(test,f)==(asked,z)
        assert q==r and test not in q
        keys.append(k3)
    assert keys[0]==keys[1]


def edge(B,i,j,u,v):
    a,b,c,e=four(i,j,u,v)
    l,r=g(i),g(j)
    scheme(B,head(i),head(j),p(i,j) if not B.grouped else pg.probe((i,j)),
           ((l,),(l,a)),[((r,),(r,y)) for y in (c,e)],(l,b),
           [(r,c),(r,e)],(l,a),frozenset((b,r)))


def flag(d,j,k,early):
    # All taps outside j,k and all opposite gate reads are made available.
    visibleX=frozenset(range(d))-{j}
    visibleY=frozenset(range(d))-{k}
    class Menu(Both):
        def views(self,e,F):
            return super().views(e,F,visibleY,visibleX)
    B=Menu(d,d,early)
    missing=tuple(X(h) for h in range(d) if h!=j)
    def arm(z):return () if z else (Y(k),)
    def signals(z):return (G[1],)+arm(z)
    select=((S(j),) if j else ())+(R(k),)
    begin=(G[0],)+missing
    left=(begin,begin+(C[0],))
    view=(True,False) if early else frozenset(B.x|{R(k)})
    scheme(B,H[0],H[1],P(k),left,
           [(signals(z),signals(z)+(C[1],)) for z in (0,1)],
           left[1]+(X(j),),[(G[1],C[1])+select+arm(z) for z in (0,1)],
           (G[0],C[0])+select+missing,view)


def schedule(n):
    """The terminal vector z is fixed once, before the order mask varies.
    After setting base=0 by coordinate flips there are 2**(n*2**(n-1))
    possible right-first functions on the relevant inputs.
    """
    size=1<<n
    every=size-1
    # Restrict the current vector to the part that varies at step i.
    # The loops actually enumerate the wider, arbitrary maps on all
    # other bits, ignoring the coordinate which is known to be zero.
    histories=0
    tables=0
    for maps in product(range(1<<(size//2)),repeat=n):
        def output(i,q):
            assert not q>>i&1
            x=(q&((1<<i)-1))|((q>>(i+1))<<i)
            return (maps[i]>>x)&1
        pivot=0
        for i in range(n):pivot|=output(i,pivot)<<i
        z=every^pivot
        reached=set()
        for mask in range(size):
            q=0
            for i in range(n):
                if mask>>i&1:
                    q|=output(i,q)<<i
                elif pivot>>i&1:q|=1<<i
            assert q==pivot
            for i in range(n):
                if not mask>>i&1:
                    # Complete preparation if it had been postponed.
                    q|=1<<i
                    q=(q&~(1<<i))|(z&(1<<i))
            reached.add(q)
            histories+=1
        assert len(reached)==size
        tables+=1
    print('Deferred schedule n,functions,histories',n,tables,histories)


def check():
    small=Local(pr.Projection(2,2,{(0,1):(0,1)}))
    edge(small,0,1,0,1)
    from local_probes import mixed
    big,_=mixed()
    edge(big,1,4,*big.edges[1,4][1:])
    count=0
    for d in range(1,7):
        for j,k,early in product(range(d),range(d),(False,True)):
            flag(d,j,k,early)
            count+=1
    print('Deferred local interfaces: two edges, waiting/early menus',count)
    for n in range(1,4):schedule(n)


if __name__=='__main__':check()
