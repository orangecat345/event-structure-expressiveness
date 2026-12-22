"""Sharp cost of adding an arbitrary subset of p raw occurrence flags.

Three kinds of writes receive a single Boolean function of the local
occurred set. The mask inputs are not separately visible. The order-sensitive
variant adds a Boolean cofactor to one kind of fresh query.
"""
from itertools import combinations,product
from collections import Counter,defaultdict,deque
from static_net import System
from lift import insert
from prime_grouped import dag

G=('G',0),('G',1)
C=('C',0),('C',1)
H=('H',0),('H',1)
def X(i):return ('x',i)
def Y(i):return ('y',i)
def S(i):return ('s',i)
def R(i):return ('r',i)
def P(i):return ('p',i)


class Expose(System):
    def __init__(self,p,l=None,conditional=False):
        self.conditional=conditional
        self.l=p if l is None else l
        assert p>0 and self.l>0
        self.p=p
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        self.read={}
        self.events=list(G+C+H)
        self.J=range(p)
        self.K=range(self.l)
        self.x={X(i) for i in self.J}
        self.y={Y(i) for i in self.K}
        self.s={S(i) for i in self.J if i}
        self.r={R(i) for i in self.K}
        self.events+=sorted(self.x|self.y|self.s|self.r|{P(i) for i in self.K})
        assert len(self.events)==2*p+3*self.l+5
        for t in (0,1):
            self.before[C[t]]={G[t]}
            self.before[H[t]]={G[t]}
            self.forbid(H[t],C[t])
            self.forbid(H[t],G[1-t])
            self.read[H[t]]=set(G)
        for sel in (self.r,self.s):
            for v,w in combinations(sel,2):self.forbid(v,w)
            for v in sel:self.before[v]=set(G)
        for i in self.J:
            self.before[X(i)]={G[0]}
        for i in self.K:
            self.before[Y(i)]={G[1]}
            self.before[P(i)]=({R(i)} if conditional else self.x|{R(i)})
            self.forbid(P(i),Y(i))
            self.read[P(i)]=({R(i)} if conditional else self.x|{R(i)})
        E=set(self.events)
        for e in E:assert self.before[e]|self.excl[e]|self.read.get(e,set())<=E

    def select(self,F):
        j=next((v[1] for v in F&self.s),0)
        k=next((v[1] for v in F&self.r),None)
        return j,k

    def views(self,e,F,opened=frozenset(),tap=frozenset()):
        tag,i=e
        guard=F&self.read[e] if e in self.read else F
        j,k=self.select(F)
        if self.conditional and tag=='p':guard=R(i) in F,Y(i) in F and X(j) not in F
        if tag=='C':write=F&self.r
        elif tag=='y':write=F&self.r,F&self.s,tuple(X(j) in F for j in sorted(tap))
        elif tag=='x':write=F&self.r,F&self.s,(i==j and Y(k) in F)
        elif tag=='s':write=F&self.r,(X(i) in F and Y(k) in F)
        elif tag=='r':write=(X(j) in F and Y(i) in F),(i in opened and Y(i) in F)
        else:write=None
        return guard,write

    def strict(self,F,opened,tap,side):
        j,k=self.select(F)
        if side==0:
            mask=sum(1<<i for i in self.J if i not in tap and X(i) in F)
            sign=bool(F&set(C)) if k is None else X(j) in F and Y(k) in F
        else:
            mask=sum(1<<i for i in self.K if i not in opened and Y(i) in F)
            sign=bool(F&set(C)) if k is None else k in opened and Y(k) in F
        return mask,sign

    def step(self,F,state,e):
        tag,i=e
        j,k=self.select(F)
        if tag=='C' and k is None:return 1
        if tag=='r':return int(X(j) in F and Y(i) in F)
        if k is not None:
            if tag=='s':return int(X(i) in F and Y(k) in F)
            if tag=='x' and i==j:return int(Y(k) in F)
            if tag=='y' and i==k:return 1
        return state


def relaxed(B,L):
    images=defaultdict(set)
    todo=deque([(frozenset(),0)])
    while todo:
        F,q=todo.popleft()
        if q in images[F]:continue
        images[F].add(q)
        for e in L[F]:todo.append((F|{e},B.step(F,q,e)))
    assert set(L)==set(images)
    for e in B.events:
        g,u={},{}
        for F,out in L.items():
            if e in F:continue
            guard,key=B.views(e,F)
            for q in images[F]:
                insert(g,(q,guard),e in out)
                if e in out:insert(u,(q,key),B.step(F,q,e))
    return sorted(Counter(map(len,images.values())).items())


def strict(B,L,opened,tap,side):
    z={F:B.strict(F,opened,tap,side) for F in L}
    a,b=B.p-len(tap),B.l-len(opened)
    assert len(set(z.values()))==1<<(1+(a,b)[side])
    for e in B.events:
        guard,update={},{}
        for F,out in L.items():
            if e in F:continue
            gv,uv=B.views(e,F,opened,tap)
            insert(guard,(z[F],gv),e in out)
            if e in out:insert(update,(z[F],uv),z[F|{e}])
    return len(set(z.values()))


def support(z,p):
    return frozenset(i for i in range(p) if (z>>i)&1)


def witnesses(B,L,opened,tap):
    # Arbitrary two distinct strings at each isolated gate, local choices
    # optional. We may choose any differing coordinate on either side.
    def histories(t,j,b):
        n=(B.p,B.l)[t]
        for z in range(1<<n):
            A=support(z,n)
            if A&(opened if t else tap) or (j in A)!=bool(b):continue
            seq=tuple((X,Y)[t](i) for i in sorted(A))
            yield seq
            yield seq+(C[t],)
    def pair(x,y,tail):
        for v in tail:
            assert v in L[x]&L[y]
            assert B.views(v,x,opened,tap)[1]==B.views(v,y,opened,tap)[1]
            x,y=x|{v},y|{v}
        return x,y
    def bases(t,f,g,selectors):
        x,y=frozenset((G[t],)+f),frozenset((G[t],)+g)
        return pair(x,y,(G[1-t],)+selectors)
    hits=0
    for j,k in product(sorted(set(B.J)-tap),sorted(set(B.K)-opened)):
        selectors=((S(j),) if j else ())+(R(k),)
        left=list(product(histories(0,j,0),histories(0,j,1)))
        right=list(product(histories(1,k,1),histories(1,k,0)))
        for (a,b),(c,d) in product(left,right):
            x,y=bases(0,a,b,selectors)
            l,r=bases(1,c,d,selectors)
            U,V=pair(x,y,d)
            W,T=pair(x,y,c)
            W2,U2=pair(l,r,a)
            assert W==W2 and U==U2
            if not B.conditional:V,T=pair(V,T,sorted(B.x-V))
            assert P(k) in L[V] and P(k) not in L[T] and P(k) not in T
            assert B.views(P(k),V,opened,tap)[0]==B.views(P(k),T,opened,tap)[0]
            hits+=1
    a,b=B.p-len(tap),B.l-len(opened)
    assert hits==a*b*4**(a+b)
    return hits


def run(pairs,conditional):
    for p,l in pairs:
        B=Expose(p,l,conditional)
        L,stats=dag(B)
        assert set().union(*L.values())==set(B.events)
        widths=relaxed(B,L)
        cost=Counter()
        total=0
        for x,y in product(range(1<<p),range(1<<l)):
            tap,opened=support(x,p),support(y,l)
            a,b=p-len(tap),l-len(opened)
            side=int(b<a)
            best=strict(B,L,opened,tap,side)
            if x==y==0:strict(B,L,opened,tap,1-side)
            cost[best]+=1
            total+=witnesses(B,L,opened,tap)
        print('Exposure',int(conditional),p,l,'events/network/widths/strict/contacts',len(B.events),stats,widths,
              sorted(cost.items()),total,flush=True)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    run(((1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(1,4),(4,1),(3,3)),False)
    run(((1,1),(2,1),(1,2),(2,2),(2,3),(3,2)),True)


if __name__=='__main__':check()
