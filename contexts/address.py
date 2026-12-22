"""Amplify a strict cost while keeping a two-code controller.

Run on configuration DAGs. The amplifier itself uses specified Boolean
predicates of its own flags. The inner tests have only raw flag views.
"""
from collections import defaultdict
from itertools import product,combinations
from math import prod
from static_net import System
import prime_grouped as pg
import local_probes as lp
from lift import insert


R=('R',)
def X(j):return ('X',j)
def Y(i,t):return ('Y',i,t)
def D(k):return ('D',k)


class Address(System):
    def __init__(self,p,lengths,inner=None):
        assert p>=2 and lengths and min(lengths)>=2
        self.p,self.lengths,self.inner=p,tuple(lengths),inner
        self.before=defaultdict(set)
        self.excl=defaultdict(set)
        self.option={}
        self.bundle=False
        self.inner_events=frozenset() if inner is None else frozenset(inner.events)
        self.stops=frozenset() if inner is None else inner.heads|inner.probes
        self.left=[X(j) for j in range(p)]
        self.right=[Y(i,t) for i,n in enumerate(lengths) for t in range(1,n+1)]
        self.targets=[y for y in self.right if y[2]<lengths[y[1]]]
        self.pairs=list(product(self.left,self.targets))
        self.digits=[D(i) for i in range((len(self.pairs)-1).bit_length())]
        self.events=self.left+self.right+self.digits+[R]+sorted(self.inner_events)
        assert len(set(self.events))==len(self.events)
        for y in self.right:
            if y[2]>1:self.before[y].add(Y(y[1],y[2]-1))
        for e in self.inner_events:
            self.before[e].update(inner.before[e])
            for f in inner.excl[e]:self.forbid(e,f)
        for e in self.stops:self.forbid(e,R)

    def address(self,F):
        d=sum(1<<v[1] for v in self.digits if v in F)
        return self.pairs[d%len(self.pairs)]

    def digits_for(self,x,y):
        d=self.pairs.index((x,y))
        return tuple(a for a in self.digits if (d>>a[1])&1)

    def views(self,e,F):
        active=R in F
        if e in self.inner_events:
            gv,uv=self.inner.views(e,F&self.inner_events)
            if e in self.stops:gv=(gv,active)
            if e[0]=='x':uv=(uv,active)
            return gv,uv
        if e==R:
            x,y=self.address(F)
            return F&self.stops,(x,x in F and y in F)
        if e[0]=='D':
            if not active:return None,False
            x,y=self.address(F|{e})
            return None,(True,x in F,x in F and y in F)
        x,y=self.address(F)
        if e[0]=='X':return None,(active,active and e==x,active and e==x and y in F)
        assert e[0]=='Y'
        guard=None
        if e[2]>1:
            prior=Y(e[1],e[2]-1)
            test=active and prior==y
            guard=test,prior in F and not(test and x in F)
        return guard,(active,active and e==y)

    def payload(self,F):
        if R not in F:return sum(1<<e[1] for e in self.left if e in F)
        x,y=self.address(F)
        return int(x in F)*(1+int(y in F))

    def basic(self,F):
        core=0 if self.inner is None else self.inner.basic(F&self.inner_events)
        return core,self.payload(F)

    def step(self,F,q,e):
        if e in self.inner_events:
            return q if R in F else self.inner.step(F&self.inner_events,q,e)
        if e==R or (R in F and e[0]=='D'):
            x,y=self.address(F|{e})
            return int(x in F and y in F)
        if R not in F:return q
        x,y=self.address(F)
        if e==x:return int(y in F)
        if e==y:return 1
        return q

    def right_code(self,F):
        """Alternative strict implementation, also when prod(lengths)<2**p."""
        return tuple(min(n-1,sum(Y(i,t) in F for t in range(1,n+1)))
                     for i,n in enumerate(self.lengths))


def right_table(net,L):
    z={F:net.right_code(F) for F in L}
    assert len(set(z.values()))==prod(net.lengths)
    for e in net.events:
        G,U={},{}
        for F,out in L.items():
            if e in F:continue
            g,u=net.views(e,F)
            insert(G,(z[F],g),e in out)
            if e in out:insert(U,(z[F],u),z[F|{e}])


def proof_keys(net,L,inner_words=((),)):
    """Inspect every pair of unequal left words, every pair of chain prefixes.

    The two left appearances may have different extra local activities.
    If a collision existed, each substitution below would be forced by
    the actual write view. No codes from a candidate optimum are used.
    """
    def pair(F,G,tail):
        for e in tail:
            assert e in L[F]&L[G]
            assert net.views(e,F)[1]==net.views(e,G)[1]
            F,G=F|{e},G|{e}
        return F,G
    left=[tuple(x for x in net.left if i>>x[1]&1) for i in range(1<<net.p)]
    right=[tuple(y for y in net.right if y[2]<=z[y[1]]) for z in product(*map(range,net.lengths))]
    checks=0
    for u,v in combinations(left,2):
        x=min(set(u)^set(v))
        a0,b0=(u,v) if x in v else (v,u)
        for au,bu in product(inner_words,repeat=2):
            a,b=a0+au,b0+bu
            A,B=map(frozenset,(a,b))
            for r,s in combinations(right,2):
                # Select the final extra signal at the first unequal chain.
                i=min(y[1] for y in set(r)^set(s))
                y=max(y for y in set(r)^set(s) if y[1]==i)
                c,d=(r,s) if y in r else (s,r)
                P=Y(i,y[2]+1)
                C,E=map(frozenset,(c,d))
                suffix=net.digits_for(x,y)+(R,)
                AC,BC=pair(A,B,c)
                AE,BE=pair(A,B,d)
                assert pair(C,E,a)==(AC,AE)
                p,t=pair(AC,BE,suffix)
                assert pair(A,B,suffix+c)==(p,BC|set(suffix))
                z=BC|set(suffix)
                assert P not in z|t
                assert P in L[z] and P not in L[t]
                assert net.views(P,z)[0]==net.views(P,t)[0]
                checks+=1
    return checks

def check(full=False):
    ins=[(2,(2,)),(2,(3,)),(3,(3,3)),(3,(2,3)),(4,(2,2,2))]
    for p,lengths in ins:
        net=Address(p,lengths)
        L,stats=pg.dag(net)
        assert len(L)==(1<<(p+len(net.digits)+1))*prod(t+1 for t in lengths)
        z,dist,keys=lp.verify(net,L)
        assert z==1<<p
        right_table(net,L)
        checks=proof_keys(net,L)
        print('Address',p,lengths,'events,net,M,widths,keys,substitutions',
              len(net.events),stats,min(z,prod(lengths)),dist,keys,checks)
    # Two columns and a one-group test, including live inner choices after R.
    for base in (lp.pr.Projection(2,2,{(0,1):(0,1)}),
                 pg.Hyper(1,4,2,4,{(0,1,2,3):('W',0,((1,0),(2,0),(3,0)))})):
        inner=lp.Local(base)
        net=Address(2,(2,2) if not inner.grouped else (2,),inner)
        L,stats=pg.dag(net)
        z,dist,keys=lp.verify(net,L)
        assert z==12
        words=[()]+[(pg.g(x[1]),x) for x in base.events if x[0]=='x']
        checks=proof_keys(net,L,words)
        print('Address with local probes (upper table only)',len(net.events),
              'net,codes,widths,keys,substitutions',stats,z,dist,keys,checks)
    # Here prod(lengths) reaches the bound for a complete 2-column example.
    inner=lp.Local(lp.pr.Projection(2,2,{(0,1):(0,1)}))
    full_cases=[inner]
    if full:full_cases.append(lp.Local(pg.Hyper(1,4,2,4,
                                  {(0,1,2,3):('W',0,((1,0),(2,0),(3,0)))})))
    for inner in full_cases:
        net=Address(2,(3,4),inner)
        L,stats=pg.dag(net)
        z,dist,keys=lp.verify(net,L)
        assert z==prod(net.lengths)==12
        words=[()]+[(pg.g(x[1]),x) for x in inner.events if x[0]=='x']
        checks=proof_keys(net,L,words)
        print('Address with exact price 12',len(net.events),
              'net,codes,widths,keys,substitutions',stats,z,dist,keys,checks)
        del L
    for p in range(2,401):
        q=1
        while 3**q<(1<<p)*(p*p+1):q+=1
        assert 3**(q-1)<(1<<p)*(p*p+1)<=3**q


if __name__=='__main__':
    from sys import argv
    check('--full' in argv)
