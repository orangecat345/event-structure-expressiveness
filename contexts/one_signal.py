"""Direct witnesses at the one-signal boundary. No SAT solver required."""
from exposure import Expose,G,C,X,Y,R,dag,insert


def waiting(F,s):
    x,y=int(X(0) in F),int(Y(0) in F)
    c,e=int(C[0] in F),int(C[1] in F)
    v=(s-x+y-int(G[1] not in F))%3
    if R(0) in F:return 3 if x and y and not s else v
    return 3*(c^e^int(G[1] not in F))+v


def early(F,s):
    x,y=int(X(0) in F),int(Y(0) in F)
    c,e=int(C[0] in F),int(C[1] in F)
    def A(a,t):return 2*a+t
    def B(a,z,t):return 4+4*a+2*z+t
    if s<2:
        if R(0) in F:return 4*x+2*(s^c^e)+x*y
        if G[0] not in F:
            if not F and s:return B(1,0,0)
            return A(1-s,s^e)
        if G[1] not in F:return B(1,x,c) if s else A(x,c)
        return A(x,s^c^e)
    z=(s-2)^x
    if R(0) in F:return 8+2*z+y
    return B(y,z,c^e)


def check():
    for conditional,h,encode in [(False,2,waiting),(True,4,early)]:
        net=Expose(1,1,conditional)
        L,stats=dag(net)
        z={F:[encode(F,s) for s in range(h)] for F in L}
        assert all(len(set(row))==h for row in z.values())
        assert {a for row in z.values() for a in row}==set(range(3*h))
        total=0
        for event in net.events:
            guard,write={},{}
            for F,ready in L.items():
                if event in F:continue
                g,u=net.views(event,F)
                for s,q in enumerate(z[F]):
                    insert(guard,(q,g),event in ready)
                    if event in ready:insert(write,(q,u),z[F|{event}][s])
            total+=len(guard)+len(write)
        print('One signal',int(conditional),'configs/starts/codes/keys',len(L),h,3*h,total)


if __name__=='__main__':check()
