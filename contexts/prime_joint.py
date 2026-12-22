"""Product of the prime surplus example and overlapping within/cross group tests."""
from collections import Counter
from itertools import product
from lift import insert, match, templates
import prime_grouped as pg
import prime_surplus as ps


def inputs(A,L):
    E,R,G,rows,f=ps.palette(4,2,2,False)
    def code(F,t):
        y=next((i for i in range(4) if ps.v(i) in F),None)
        j=next((i for i in range(4) if ps.a(i) in F),None)
        q=rows[y] if y is not None else G if ps.G in F else R if ps.O in F else E
        z=q[t%len(q)]
        return z if j is None else f[j][z]
    q={F:tuple(code(F,t) for t in range(4)) for F in L}
    delta=lambda F:tuple(int(e in F) for e in A.events)
    # Pick offsets giving a nonempty oriented contact between the chosen columns.
    options=Counter()
    for X,Y,i,j in product(L,L,range(4),range(4)):
        if X!=Y and len(X)<=len(Y) and q[X][i]==q[Y][j]:
            base=tuple((b-a)%3 for a,b in zip(delta(X),delta(Y)))
            options[base,len(Y)-len(X),i,j]+=1
    base,w,i,j=max(options,key=lambda t:(options[t],t))
    def col(u,t,X):
        d=tuple((a+b)%3 for a,b in zip(base,delta(X))) if u==0 else delta(X)
        return 'col',q[X][t],len(X)+(w if u==0 else 0),d
    z={(u,t):{X:col(u,t,X) for X in L} for u,t in product(range(2),range(4))}
    left,right=(0,i),(1,j)
    contact=match(z[left],z[right])
    assert len(contact)==options[base,w,i,j]>0
    dom={X for X,Y in contact}
    up={F for F in L if any(Y<=F for X,Y in contact)}
    assert dom.isdisjoint(up)
    U,V,W=templates(L,contact)
    T={F:U[F] if F in up else ('T',F) for F in L}
    assert not set(T.values())&set(V.values())
    assert all(W[X]==T[Y] for X,Y in contact)
    return q,z,dict(U=U,V=V,W=W,T=T),('B',left,right),len(contact)


def check():
    A=ps.PrimeSurplus(4,2)
    LA,_=pg.dag(A)
    q,z,cross,lab,count=inputs(A,LA)
    # Different positions of the shared gate exercise both possible control roles.
    edges={(0,1,2,3):('W',0,((1,0),(2,0),(3,0))),
           (1,4):lab,(4,5,6,7):('W',1,((1,0),(2,0),(3,0)))}
    C,LC,stats=pg.local(2,4,2,8,edges)
    verify(A,LA,C,LC,q,z,cross)
    print(f'Prime surplus x mixed restriction: contact={count}, net={stats}, '
          f'configurations={len(LA)}*{len(LC)}={len(LA)*len(LC)}')


def verify(A,LA,C,LC,q,z,cross):
    def code(X,role):
        if role[0]=='O':return 'O',X
        if role[0]=='first':return z[role[1]][X]
        if role[0]=='cross':return cross[role[2]][X]
        _,(_,_,pattern),reset,chosen=role
        reps=set(range(4))-{i for i,j in pattern}
        known=frozenset(q[X][i] for i in reps)
        diff=frozenset(q[X][i] for i in chosen)-known
        return 'seen',X,known,frozenset() if reset else diff
    seen={}
    # The assigned code depends on configurations. Thus all joint squares commute.
    for Y in LC:
        role=C.role(Y)
        seen[Y]={X:code(X,role) for X in LA}
    for net,L,side in ((A,LA,0),(C,LC,1)):
        ng=nu=0
        for e in net.events:
            guard,update={},{}
            for F,out in L.items():
                if e in F:continue
                gv,uv=net.views(e,F)
                for B in (LC if side==0 else LA):
                    X,Y=(F,B) if side==0 else (B,F)
                    val=seen[Y][X]
                    insert(guard,(val,e,gv),e in out)
                    if e in out:
                        target=seen[Y][X|{e}] if side==0 else seen[Y|{e}][X]
                        insert(update,(val,e,uv),target)
            ng+=len(guard)
            nu+=len(update)
        print(f'Joint prime test side {side} guard/update keys={ng}/{nu}')


if __name__=='__main__':check()
