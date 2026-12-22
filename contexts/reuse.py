"""Separate retained costs from their asymptotic rate on one prime structure."""
from itertools import product
from exposure import Expose,G,C,X,Y,S,R,P,dag,insert
from anchors import Phased,substitutions,table


class GateOnly(Expose):
    def views(self,e,F,opened=frozenset(),tap=frozenset()):
        guard,write=super().views(e,F,opened,tap)
        if e in G:write=G[1-e[1]] in F
        return guard,write


def code(B,F,side,w,z):
    """The three code ranges are shared between one- and two-gate states."""
    m=1<<B.p
    x=sum(1<<i for i in B.J if X(i) in F)
    y=sum(1<<i for i in B.K if Y(i) in F)
    c=int(C[0] in F)
    d=int(C[1] in F)
    def core(a,u,v,b):return 2*((a*m+u)*m+v)+b
    def extra(w,z,b):return 4*m*m+2*(w*m+z)+b
    if not F:return (side*2+w)*m+z
    if G[1] not in F:
        if side:return extra(w,z^x,c)
        return core(w,x,z,c)
    if G[0] not in F:
        if not side:return extra(w,z^y,d)
        return core(w,z,y,d)
    j,k=B.select(F)
    t=c^d^w
    if k is None:
        return core(1,z^x,y,t) if side else core(0,x,z^y,t)
    if side:return extra(t,z^x,int(Y(k) in F))
    return core(t,x,z^y,int(X(j) in F and Y(k) in F))


def verify(B,L):
    m=1<<B.p
    assert m==1<<B.l
    K=4*m*(m+1)
    starts=list(product(range(2),range(2),range(m)))
    z={F:[code(B,F,*s) for s in starts] for F in L}
    assert all(len(set(a))==4*m for a in z.values())
    assert {q for a in z.values() for q in a}==set(range(K))
    keys=0
    for e in B.events:
        guard,update={},{}
        for F,out in L.items():
            if e in F:continue
            g,w=B.views(e,F)
            for i,q in enumerate(z[F]):
                insert(guard,(q,g),e in out)
                if e in out:insert(update,(q,w),z[F|{e}][i])
        keys+=len(guard)+len(update)
    return len(starts),K,keys


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for conditional,d in product((False,True),(1,2,3)):
        B=GateOnly(d,d,conditional)
        L,stats=dag(B)
        data=verify(B,L)
        m=1<<d
        A=Phased(d,d,conditional)
        assert table(A,L,set(),set(),2)[0]==2*(m+1)
        print('Gate-only',int(conditional),d,'configs/table/starts/codes/keys',len(L),2*(m+1),*data,flush=True)


if __name__=='__main__':check()
