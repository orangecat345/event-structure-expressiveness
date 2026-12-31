"""Common-transport pulse model. Integer and rational tests, no floating-point decisions."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations,product,permutations
from random import Random
from collections import Counter
from meter import need
@dataclass(frozen=True)
class Model:
    delay: object
    opening: object=0
    high: object=0
    low: object=0
    ticks: bool=False
    @property
    def span(self):return self.delay-self.opening-self.high
    @property
    def has_low(self):return self.low>0 and not(self.ticks and self.low==1)
    def validate(self,w):
        need(len(w)>=2 and min(w)>0 and 0<=self.opening<=self.delay and min(w)>=self.high)
        need((not self.high and not self.low and not self.opening)or(self.high>0 and self.low>0))
        if self.ticks:need(all(isinstance(x,int)for x in (*w,self.delay,self.opening,self.high,self.low)))
def ceil_log(n):return (n-1).bit_length()
def costs(w,m):
    m.validate(w)
    widths=sorted(w)
    n=len(w);s=0;L=A=0
    for k in range(1,n):
        if not m.high:
            if s+(k if m.ticks else 0)<m.span:A=L=k
        else:
            if s+k*m.low<=m.span:L=k
            if (s+m.low+k-1<=m.span if m.ticks else
                (s+m.low<m.span or k==1 and m.low<=m.span)):A=k
        s+=widths[k-1]
    need(0<=L<=A and bool(A)==bool(L))
    if not A:return dict(A=0,L=0,before=0,fixed=0,boolean=0,depth=0)
    if not m.has_low:
        return dict(A=A,L=L,before=n*(n-1),fixed=A,boolean=1,depth=ceil_log(A+1))
    b=(A+L-1)//L
    u=min(A+1,(A+b-1)//b+L*(3+ceil_log(b)))
    exact=(L==A or min(w)+(2 if m.ticks else 0)>=m.low)
    return dict(A=A,L=L,before=n*(n-1)*2,fixed=2*A,boolean=2*A,
                upper=u,depth=A+1 if exact else None)
def direct(w,starts,m):
    """Denotational evaluator. Translate, clip, unite, drop short highs, bridge short lows."""
    now=max(starts)+m.opening
    intervals=[]
    for a,b in sorted((max(now,x+m.delay),x+v+m.delay)for x,v in zip(starts,w)):
        if b<=a:continue
        if intervals and a<=intervals[-1][1]:
            intervals[-1]=(intervals[-1][0],max(intervals[-1][1],b))
        else:intervals.append((a,b))
    good=[]
    for a,b in intervals:
        if b-a<m.high:continue
        if good and a-good[-1][1]<m.low:good[-1]=(good[-1][0],b)
        else:good.append((a,b))
    return good
def order(w,starts):
    ends=[x+v for x,v in zip(starts,w)]
    pairs=[]
    for i in sorted(range(len(w)),key=lambda j:(starts[j],j)):
        if not pairs or starts[i]>ends[pairs[-1][1]]:pairs.append([i,i])
        else:
            j=pairs[-1][1]
            if (ends[i],-i)>(ends[j],-j):pairs[-1][1]=i
    last=max(range(len(w)),key=lambda j:(starts[j],-j))
    return pairs,last
def code(w,starts,m,k,u,v):
    d=starts[v]-starts[u]-w[u]
    need(u!=v)
    if k=='G':return d>=m.low
    return d<=m.span if m.high else d<m.span
def all_tests(w,starts,m):
    return {(k,i,j):code(w,starts,m,k,i,j)
       for k in ('HG' if m.has_low else 'H')for i,j in permutations(range(len(w)),2)}
def raw_order(w,p):
    inst=[(x+j*w[i],(i,j))for i,x in enumerate(p)for j in (0,1)]
    return tuple(tuple(i for x,i in inst if x==t)for t in sorted(set(x for x,i in inst)))
class Oracle:
    """Apart from the order below, a decision procedure may see only H and G replies."""
    def __init__(self,w,x,m):
        self.pairs,self.last=order(w,x)
        self.answers=[]
        self.ask=lambda k,u,v:code(w,x,m,k,u,v)
    def H(self,i):return self.probe('H',self.pairs[i][1],self.last)
    def G(self,i,j):return self.probe('G',self.pairs[i][1],self.pairs[j+1][0])
    def probe(self,k,u,v):
        s=self.ask(k,u,v)
        self.answers.append((k,u,v,s))
        return s
def evaluate(o,limits,method,filtered,yesno=False):
    """A positive result means 1 or more EXTRA notifications."""
    A,L=limits['A'],limits['L']
    last=len(o.pairs)-2
    left=max(0,last+1-A)
    if last<left:return 0
    if not filtered:
        if yesno:return int(o.H(last))
        if method=='list':return sum(o.H(i)for i in range(left,last+1))
        end=last+1
        while left<end:
            j=(left+end)//2
            if o.H(j):end=j
            else:left=j+1
        return last+1-end
    if method=='list':
        return sum(o.H(i)&o.G(i,i)for i in range(left,last+1))
    if method=='scan':
        while left<=last and not o.H(left):left+=1
        return sum(o.G(i,i)for i in range(left,last+1))
    need(method=='group')
    width=(A+L-1)//L
    hits=0;groups=0
    while last>=left and groups<L:
        k=max(left,last-width+1)
        if not o.G(k,last):
            last=k-1
            continue
        lo=k;hi=last
        while lo<hi:
            j=(lo+hi+1)//2
            if o.G(j,last):lo=j
            else:hi=j-1
        if not o.H(lo):break
        hits+=int(o.G(lo,lo))
        groups+=1;last=lo-1
        if yesno and hits:return hits
    return hits
def check(w,p,m):
    m.validate(w)
    need(len(w)==len(p)and(not m.ticks or all(isinstance(x,int)for x in p)))
    truth=len(direct(w,p,m))-1
    lim=costs(w,m);A,L=lim['A'],lim['L']
    need(0<=truth<=L,w,p,m,truth,lim)
    for method in ('list','scan','group'):
        for yn in (False,True):
            o=Oracle(w,p,m)
            ans=evaluate(o,lim,method,m.has_low,yn)
            need(bool(ans)==bool(truth)if yn else ans==truth,w,p,m,truth,ans,o.answers)
            n=len(o.answers)
            if method=='list':budget=lim['boolean'if yn else'fixed']
            elif not m.has_low or not A:budget=1 if yn and A else lim['depth']
            elif method=='scan':budget=A+1
            else:
                b=(A+L-1)//L;budget=(A+b-1)//b+L*(3+ceil_log(b))
            need(n<=budget,'queries',method,n,budget)
    return truth
def layout(w,A):
    # Widths here are freely permuted once, when choosing the worst raw order.
    v=sorted(w)
    return tuple(v[A:-1]+[v[A-1]]+list(reversed(v[:A-1]))+[v[-1]])
def schedule(v,rev):
    # rev lists actual gaps from the most recent to the oldest.
    need(len(rev)+1==len(v)and min(rev)>0)
    points=[0]
    for i,g in enumerate(reversed(rev)):points.append(points[-1]+v[i]+g)
    return points
def witnesses(w,m):
    lim=costs(w,m);A,L=lim['A'],lim['L']
    if not A:return (0,0)
    v=layout(w,A);n=len(v);z=m.span
    far=max(z,m.low)+1
    if m.ticks:t=1
    else:
        spread=z-sum(v[n-A:n-1])-m.low
        t=min([F(1,4),F(min(w),4)]+([F(m.low,4)]if m.low else[])+([F(spread,2*A+4)]if spread>0 else[]))
    single=0;wide=0
    def position(g):return schedule(v,g+[far]*(n-1-len(g)))
    def both(g0,g1,key):
        nonlocal single
        p,q=position(g0),position(g1)
        need(raw_order(v,p)==raw_order(v,q))
        need({check(v,p,m),check(v,q,m)}=={0,1}if m.has_low else abs(check(v,p,m)-check(v,q,m))==1)
        a,b=all_tests(v,p,m),all_tests(v,q,m)
        need({k for k in a if a[k]!=b[k]}=={key},key,w,m,g0,g1)
        single+=1
    for k in range(1,A+1):
        prefix=[t]*(k-1)
        span=z-sum(prefix)-sum(v[n-k:n-1])
        i=n-1-k
        if m.has_low:
            both(prefix+[m.low],prefix+[m.low-t],('G',i,i+1))
        if m.high:both(prefix+[span],prefix+[span+t],('H',i,n-1))
        else:both(prefix+[span],prefix+[span-t],('H',i,n-1))
    need(single==lim['fixed'])
    if m.has_low:
        need(check(v,position([m.low]*L),m)==L)
        if lim['depth']is not None:
            value=m.low-t if A==L else t
            for j in range(A):
                g=[value]*A
                h=g.copy();h[j]=m.low
                both(g,h,('G',n-2-j,n-1-j))
                h[j]=far
                need(check(v,position(h),m)==0)
                wide+=1
        s=(A+1)//2
        p=max(1,L//4)
        need(sum(v[n-s:n-1])+p*m.low+(s-p)*t<=z)
        # Probe every marked-subset construction in the small configurations.
        for group in combinations(range(s),p):
            g=[m.low-t if j in group else t for j in range(s)]
            need(check(v,position(g),m)==0)
            for j in group:
                h=g.copy();h[j]=m.low
                both(g,h,('G',n-2-j,n-1-j))
    return single,wide
def run():
    trials=Counter()
    models=[Model(d,ticks=True)for d in (0,1,2,4,7)]
    models.extend(Model(c+h+z,c,h,g,True)for c,h,g,z in [(0,1,1,0),(0,1,1,4),(1,1,2,1),(1,1,2,2),(1,1,2,5),(1,1,3,7),(2,1,4,8)])
    for w in product((1,2,3),repeat=3):
        for p in product(range(8),repeat=3):
            if min(p):continue
            for model in models:
                check(w,p,model);trials['integer_triples']+=1
    R=Random(130832)
    for j in range(6000):
        ticks=j%2==0
        def time(a):return a if ticks else F(a,7)
        n=R.randint(2,10)
        w=[time(R.randint(1,20))for _ in range(n)]
        points=[time(R.randint(-45,80))for _ in range(n)]
        h=time(1);c=time(R.randint(0,6));g=time(R.randint(1,30));d=time(R.randint(0,81))
        m=Model(d,ticks=ticks)if j%7==0 else Model(c+d,c,h,g,ticks)
        check(w,points,m);trials['random']+=1
        if j%4<2:
            x,y=witnesses(w,m)
            trials['one_bit_pairs']+=x;trials['common_base']+=y
    for ticks in (False,True):
        for g in (1,2,7,31):
            for d in (g,g+2,g*2,3*g,23):
                w=[1]*9;m=Model(d+1,0,1,g,ticks)
                x,y=witnesses(w,m)
                trials['one_bit_pairs']+=x;trials['common_base']+=y
    w=[1]*1025
    for g,upper in ((2000,14),(1,1025)):
        m=Model(3501,0,1,g,False)
        limits=costs(w,m)
        need(limits['A']==1024 and limits['upper']==upper)
        for i in (0,473,1023):
            x=[F(1,10)for _ in range(1024)]
            x[i]=g
            p=schedule(w,x)
            need(check(w,p,m)==1)
            trials['long']+=1
    return dict(trials)
if __name__=='__main__':print(run())
