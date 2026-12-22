"""Retained starts of the optional-signal experiments, with and without gate reads.

All lower-bound substitutions use only the declared keys, with the
extra gate bits available. The upper bound uses those bits.
"""
from itertools import product
from math import gcd
from fractions import Fraction
from exposure import Expose,G,C,H,X,Y,S,R,P,support,dag,insert,relaxed


class Phased(Expose):
    def views(self,e,F,opened=frozenset(),tap=frozenset()):
        guard,write=super().views(e,F,opened,tap)
        tag,i=e
        if tag in ('C','x','y'):
            own=i if tag=='C' else int(tag=='y')
            write=write,G[1-own] in F
        return guard,write


def split(m,n,h):
    """Choose how many starts store the right vector."""
    assert m>=1 and n>=1 and h>=1
    a,b=m-1,n-1
    if not (a+b):return 0,2*h
    r=h*a//(a+b)
    candidates=[(2*(h+max(a*(h-t),b*t)),t) for t in (r,r+1) if t<=h]
    K,r=min(candidates)
    return r,K


def pack(sizes):
    """Number the zero payload of start i by i, reusing numbers across phases."""
    h=len(sizes)
    out=[]
    offset=h
    for i,d in enumerate(sizes):
        assert d>=1
        out.append([i]+list(range(offset,offset+d-1)))
        offset+=d-1
    assert offset==sum(sizes)
    return out


def table(B,L,opened,tap,h,rr=None):
    a,b=B.p-len(tap),B.l-len(opened)
    m,n=1<<a,1<<b
    r,K=split(m,n,h)
    if rr is not None:
        r=rr
        K=2*max(m*(h-r)+r,(h-r)+n*r)
    A=[m]*(h-r)+[1]*r
    D=[1]*(h-r)+[n]*r
    left=pack([2*t for t in A])
    right=pack([2*t for t in D])
    joint=pack([s*t for s,t in zip(A,D)])
    last=pack([2*t for t in A])
    Xs=sorted(set(B.J)-tap)
    Ys=sorted(set(B.K)-opened)
    codes={}
    for F in L:
        j,k=B.select(F)
        x=sum(1<<w for w,i in enumerate(Xs) if X(i) in F)
        y=sum(1<<w for w,i in enumerate(Ys) if Y(i) in F)
        image=[]
        for s in range(h):
            mode=s>=h-r
            u,v=(0,y) if mode else (x,0)
            if not F:q=s
            elif G[1] not in F:q=left[s][2*u+int(C[0] in F)]
            elif G[0] not in F:q=right[s][2*v+int(C[1] in F)]
            elif k is None:q=joint[s][u+v]
            elif mode:q=last[s][int(Y(k) in F)]
            else:q=last[s][2*u+int((X(j) in F) and (Y(k) in F))]
            image.append(q)
        assert len(set(image))==h
        codes[F]=image
    assert {q for row in codes.values() for q in row}==set(range(K))
    keys=0
    for e in B.events:
        guards,writes={},{}
        for F,out in L.items():
            if e in F:continue
            g,w=B.views(e,F,opened,tap)
            for s,z in enumerate(codes[F]):
                insert(guards,(z,g),e in out)
                if e in out:insert(writes,(z,w),codes[F|{e}][s])
        keys+=len(guards)+len(writes)
    return K,keys

def substitutions(B,L,opened,tap):
    """Asymmetric substitutions. The two positive inputs share a start.
    The two alternative inputs may use arbitrary and different starts.
    """
    def sample(side,i,bit):
        for word in range(1<<(B.l if side else B.p)):
            A=support(word,B.l if side else B.p)
            if A & (opened if side else tap) or (i in A)!=bit:continue
            for mark in (False,True):
                yield (G[side],)+tuple((X,Y)[side](t) for t in sorted(A))+((C[side],) if mark else ())
    def same(F,D,seq):
        for e in seq:
            assert e in L[F]&L[D]
            assert B.views(e,F,opened,tap)[1]==B.views(e,D,opened,tap)[1]
            F,D=F|{e},D|{e}
        return F,D
    count=0
    for j,k in product(sorted(set(B.J)-tap),sorted(set(B.K)-opened)):
        sel=((S(j),) if j else ())+(R(k),)
        for u,x,v,y in product(sample(0,j,1),sample(0,j,0),sample(1,k,1),sample(1,k,0)):
            a,b,c,d=map(frozenset,(u,x,v,y))
            uv,xv=same(a,b,v)
            vu,yu=same(c,d,u)
            assert uv==vu
            xvs,yus=same(xv,yu,sel)
            uvs,xsv=same(a,b,v[:1]+sel+v[1:])
            assert xsv==xvs and uvs==uv|set(sel)
            if not B.conditional:uvs,yus=same(uvs,yus,sorted(B.x-uvs))
            assert P(k) not in uvs|yus
            assert P(k) not in L[uvs] and P(k) in L[yus]
            assert B.views(P(k),uvs,opened,tap)[0]==B.views(P(k),yus,opened,tap)[0]
            count+=1
    a,b=B.p-len(tap),B.l-len(opened)
    assert count==a*b*4**(a+b)
    return count


def prices():
    total=0
    for a,b in product(range(9),repeat=2):
        m,n=1<<a,1<<b
        x,y=m-1,n-1
        rate=2+Fraction(2*x*y,x+y or 1)
        period=(x+y)//gcd(x,y) if x+y else 1
        assert min(m,n)+1<=rate<=2*min(m,n)
        for h in range(1,101):
            r,K=split(m,n,h)
            assert K==min(2*(h+max(x*(h-j),y*j)) for j in range(h+1))
            assert ((K==rate*h)==(h%period==0)) and K>=rate*h
            total+=1
        assert split(m,n,period)[1]==rate*period
    return total


def check(full=False):
    if not __debug__:raise RuntimeError('Enable assertions')
    print('Phased exact price/period',prices())
    for conditional in (False,True):
        for p,l in ((1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)):
            if not full and (p,l)==(3,3):continue
            B=Phased(p,l,conditional)
            L,stats=dag(B)
            assert len(relaxed(B,L))==2
            menus=costs=contacts=keys=0
            for x,y in product(range(1<<p),range(1<<l)):
                tap,opened=support(x,p),support(y,l)
                contacts+=substitutions(B,L,opened,tap)
                menus+=1
                tests=[(h,None) for h in (1,2,3,5)]
                if not x and not y:tests+=[(4,r) for r in range(5)]
                for h,r in tests:
                    K,ns=table(B,L,opened,tap,h,r)
                    if h==1:assert K==2<<(min(p-len(tap),l-len(opened)))
                    keys+=ns
                    costs+=1
            print('Phased',int(conditional),p,l,'configs/menus/tables/keys/substitutions',
                  len(L),menus,costs,keys,contacts,flush=True)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='include three-by-three tables')
    check(parser.parse_args().full)
