"""Exhaust the masked experiment on small controllers, including order dependence."""
from collections import defaultdict
from itertools import product,combinations

WORDS={w[:j] for w in ('b','dac','cab','cba') for j in range(len(w)+1)}
ALPH='abcd'
# Each table is (full transition table for a,b,c,d, C, D with a absent).
# Type assignments may differ on stale inputs.
BINARY=((0,0),(1,1),(1,1),(1,1),(1,0),(1,0))
THREE=((0,0,1),(1,2,1),(1,1,1),(1,1,1),(1,0,1),(1,0,0))
# Keep ca apart from the empty code and assign C(ca)=0.
BAD_T=((2,2,2,2),(1,3,1,1),(1,1,1,1),(1,1,1,1),(1,0,1,0),(1,0,0,0))


def put(x,i,v):
    return x[:i]+(v,)+x[i+1:]


class Machine:
    def __init__(self,tables,extra=False,read=False):
        self.ts=tables
        self.n=len(tables)
        self.extra,self.read=extra,read
        self.root=(0,)*self.n+(0,)

    def step(self,q,i,e,h=None):
        z=self.ts[i][ALPH.index(e)][q[i]]
        if self.read and e=='b' and 'a' in h:z=0
        result=put(q,i,z)
        if self.extra:
            # Last writer, seen in a genuine cross-component swap.
            result=put(result,self.n,i)
        return result

    def c(self,q,i):
        return self.ts[i][4][q[i]]

    def tau(self,q,i):
        if not self.c(q,i):return 1
        if self.ts[i][5][q[i]]:return 0
        return 2

    def apply(self,state,i,word):
        q,h=state
        for e in word:
            q=self.step(q,i,e,h[i])
            h=put(h,i,h[i]+e)
            assert h[i] in WORDS
        return q,h

    def validate(self):
        n=self.n
        states={(self.root,('',)*n)}
        todo=list(states)
        classes=defaultdict(set)
        while todo:
            q,h=todo.pop()
            classes[tuple('cab' if w=='cba' else w for w in h)].add(q)
            for i,w in enumerate(h):
                for e in ALPH:
                    if e in w:continue
                    yes=w+e in WORDS
                    if e=='c':assert self.c(q,i)==yes
                    if e=='d':assert ('a' not in w and self.ts[i][5][q[i]])==yes
                    if yes:
                        pair=self.apply((q,h),i,e)
                        if pair not in states:
                            todo.append(pair)
                            states.add(pair)
        # The a,b guards use the whole local configuration.
        for u,v in product(WORDS,repeat=2):
            if set(u)==set(v):
                assert all((u+e in WORDS)==(v+e in WORDS) for e in 'ab')
        return len({q for q,h in states}),max(map(len,classes.values()))


def batches(machine,n_batches):
    n=machine.n
    exceptions,stars,total=0,0,0
    width=defaultdict(set)
    initial={}
    determ={}
    for j in product(range(n_batches+1),repeat=n):
        for v0 in product(range(2),repeat=n):
            total+=1
            state=machine.root,('',)*n
            for i,b in enumerate(v0):
                if b:state=machine.apply(state,i,'c' if j[i] else 'd')
            v=v0
            assert tuple(int(machine.tau(state[0],i)!=0) for i in range(n))==v
            for k in range(1,n_batches+1):
                q=state[0]
                a={i for i in range(n) if 0<j[i]<k}
                b={i for i in range(n) if j[i]==k}
                rest=sorted(set(range(n))-a)
                hit=set()
                for size in range(len(rest)+1):
                    for ss in combinations(rest,size):
                        hyp=state
                        for i in ss:hyp=machine.apply(hyp,i,'a' if v[i] else 'cb')
                        # The union detector is a function of (Q,V,A) only.
                        hit.update(i for i in ss if v[i] and machine.c(hyp[0],i)==0)
                key=(k,q,v,tuple(sorted(a)))
                assert initial.setdefault(key,hit)==hit
                assert all(j[i] for i in hit)
                for i in sorted(b):state=machine.apply(state,i,'a' if v[i] else 'cb')
                t=tuple(machine.tau(state[0],i) for i in range(n))
                e1={i for i in range(n) if i not in b and t[i]!=v[i]}
                assert all(j[i] for i in e1)
                e2={i for i in b if v[i] and t[i]==1}
                assert e2<=hit
                e=e1|e2
                star={i for i in b if t[i]==2}
                assert star=={i for i in range(n) if t[i]==2}-e
                v=tuple(x^(i in b) for i,x in enumerate(v))
                assert all(i in e|star or t[i]==v[i] for i in range(n))
                exceptions+=len(e)
                stars+=len(star)
            key=state[0],v
            for i,x in enumerate(v):state=machine.apply(state,i,'a' if x else 'b')
            y=tuple(machine.c(state[0],i) for i in range(n))
            if determ.setdefault(key,y)!=y:raise ValueError('terminal update sees hidden flags')
            assert all(j[i] or x==y[i] for i,x in enumerate(v))
            width[tuple('*' if j[i] else v[i] for i in range(n))].add(state[0])
    return total,exceptions,stars,max(map(len,width.values()))


def audit():
    if not __debug__:raise RuntimeError('Enable assertions')
    # Three local tables, all mixtures, with and without explicit last writer.
    totals=[0]*3
    counts=0
    for ts in product((BINARY,THREE,BAD_T),repeat=3):
        for extra in (False,True):
            machine=Machine(ts,extra)
            k,w=machine.validate()
            for r in (1,2):
                t,e,d,u=batches(machine,r)
                assert u<=w
                totals=[a+b for a,b in zip(totals,[t,e,d])]
                counts+=1
    print('full X^3 controllers',counts//2,'one/two batch checks',counts)
    print('assignments, exceptions, active stars',*totals)
    assert min(totals)>0
    # The extra read makes the terminal answer depend on occurrence flags.
    control=Machine([BINARY]*3,read=True)
    assert control.validate()==(8,1)
    try:batches(control,2)
    except ValueError as err:assert str(err)=='terminal update sees hidden flags'
    else:raise AssertionError('should reject the extra-read control')
    print('extra-read negative control K=8 W=1 detected')


if __name__=='__main__':audit()
