"""Dense code numbers for ANY number of independent loops at w=2**q-1.
No product graph is generated. One step uses the old number and one input.
"""
from collections import Counter,deque
from functools import lru_cache
from itertools import product,permutations
from math import prod
import argparse,random
from reference import demand
from corner import step,out,blocked
from grids import mode
from controller import Answer
HIGH=(28,29,31,33)
LOW={28:21,29:19}
PRE=(31,33)
LOCAL=tuple((x,y)for x in range(8)for y in range(256)if not x&blocked(y))
def fold(p):return (p[0],tuple(((p[1]>>(2*h))&3).bit_count()for h in range(4)))
SORTED=sorted({fold(p)for p in LOCAL})
F={p:SORTED.index(fold(p))for p in LOCAL}
def kind(a):return a//2 if a<8 else a-4
@lru_cache(None)
def axis(mask):
    demand(type(mask)==int and 0<=mask<8,'mask')
    shifted={s for s,(x,y) in enumerate(SORTED)if x&mask and any(y)}
    table=[]
    for line in mode().splitlines():
        t=list(map(int,line.split()))
        table.append({p:b for p,b in zip(t[1::2],t[2::2])if p not in shifted})
    table.extend({p:0}for p in sorted(shifted))
    outputs=[]
    updates={}
    for i,row in enumerate(table):
        obs={Answer(*out(p),p[0]&mask)for p in LOCAL if F[p]in row}
        demand(len(obs)==1,'variable readout')
        outputs.append(obs.pop())
        for k in range(8):
            post={(F[p],F[u])for p in LOCAL if F[p]in row for a in range(12)if kind(a)==k
                  and (u:=step(p,a))is not None}
            if not post:continue
            z={v for f,v in post}
            opts=[j for j,h in enumerate(table) if z<=h.keys()]
            demand(opts,'no new group')
            j=min(opts,key=lambda v:(v in HIGH,v))
            if j not in HIGH:case='plain'
            elif len(z)==1:
                bit=table[j][next(iter(z))]
                case='one' if bit else 'zero'
                demand(bit or j in PRE,'no 0 terminal')
            else:
                demand(i in PRE and i-3==j if i==31 else i==33 and j==29,'predecessor')
                demand(all(row[f]==table[j][v]for f,v in post),'orientation')
                case='preserve'
            updates[i,k]=j,case
    for h,l in LOW.items():
        C=set(table[h])&set(table[l])
        demand(len(C)==1 and table[h][next(iter(C))]==0,'centre labels')
        for p in LOCAL:
            if F[p]not in C:continue
            for a in range(12):
                v=step(p,a)
                if v is None:continue
                k=kind(a)
                demand(updates[l,k][0]==updates[h,k][0] and
                       sum(F[v]in t for t in table)==1,'failed rejoin')
    demand(len(table)==50+2*mask.bit_count(),'wrong number of blocks')
    return table,outputs,updates

class Penultimate:
    def __init__(self,masks):
        self.masks=tuple(masks)
        self.q=q=len(self.masks)
        if not q:raise ValueError('at least one axis')
        self.blocks,self.outputs,self.update=zip(*(axis(j)for j in masks))
        self.radix=tuple(map(len,self.blocks))
        self.base=prod(self.radix)
        self.fibre=2*4**(q-1)
        self.size=self.base+q*self.fibre
        self.start=0
    def encode(self,g,plane=-1):
        if len(g)!=self.q or not -1<=plane<self.q:raise ValueError('dimension')
        v=0
        if plane<0:
            for a,r in zip(g,self.radix):
                if not 0<=a<r:raise ValueError('label')
                v=v*r+a
            return v
        for i,a in enumerate(g):
            choices=PRE if i==plane else HIGH
            v=v*len(choices)+choices.index(a)
        return self.base+self.fibre*plane+v
    def decode(self,c):
        if not 0<=c<self.size:raise ValueError(c)
        g=[0]*self.q
        plane=-1
        if c>=self.base:plane,c=divmod(c-self.base,self.fibre)
        for i in range(self.q-1,-1,-1):
            if plane<0:c,g[i]=divmod(c,self.radix[i])
            else:
                r=PRE if plane==i else HIGH
                c,k=divmod(c,len(r));g[i]=r[k]
        return g,plane
    def read(self,c):
        g,_=self.decode(c)
        return tuple(t[j]for t,j in zip(self.outputs,g))
    def step(self,c,i,a):
        if i not in range(self.q)or a not in range(12):raise ValueError((i,a))
        g,b=self.decode(c)
        if (g[i],kind(a))not in self.update[i]:raise ValueError('action absent')
        j,case=self.update[i][g[i],kind(a)]
        g[i]=j
        if not all(u in HIGH for u in g):return self.encode(g)
        if case=='one':return self.encode(g)
        if case=='zero':return self.encode(g,i)
        demand(case=='preserve','unexpected high target')
        if b==i:
            g[i]=LOW[j]
            return self.encode(g)
        return self.encode(g,b)
    def supports(self,c,points):
        g,b=self.decode(c)
        if any(F[x]not in t[j]for t,j,x in zip(self.blocks,g,points)):return False
        if not all(u in HIGH for u in g):return True
        flags=[t[j][F[x]]for t,j,x in zip(self.blocks,g,points)]
        return flags[b]==0 if b>=0 else any(flags)

def fixed(m):
    # All local words land on the same B fork via the high route.
    # Only the order of the modules changes.
    c=m.start
    for i in range(m.q):
        for a in (8,9,10,11):c=m.step(c,i,a)
    answers=[]
    for last in range(m.q):
        d=c
        for i in [i for i in range(m.q)if i!=last]+[last]:
            for a in (1,6,7,3):d=m.step(d,i,a)
        g,b=m.decode(d)
        demand(g==[19 if i==last else 29 for i in range(m.q)]and b==-1,'last word')
        answers.append(d)
    demand(len(set(answers))==m.q,'lost last axis')
    return answers

def test(m,seed,n=2000):
    rng=random.Random(seed)
    P=[(0,0)]*m.q
    tags=[0]*m.q
    c=m.start
    for _ in range(n):
        i=rng.randrange(m.q)
        a,p=rng.choice([(a,p)for a in range(12)if(p:=step(P[i],a))is not None])
        P[i]=p
        tags[i]=m.update[i][tags[i],kind(a)][0]
        c=m.step(c,i,a)
        g,b=m.decode(c)
        demand(m.encode(g,b)==c and m.supports(c,P),'not supported')
        demand(m.read(c)==tuple(Answer(*out(x),x[0]&mask)for x,mask in zip(P,m.masks)),'wrong observation')
        diff=[j for j in range(m.q)if g[j]!=tags[j]]
        demand(len(diff)<=1 and all(g[j]==LOW.get(tags[j])and m.blocks[j][tags[j]][F[P[j]]]==0 for j in diff),'drift')
    for _ in range(500):
        y=rng.randrange(m.size)
        demand(m.encode(*m.decode(y))==y,'bad dense numbering')
    return n

def verify():
    report=[dict(mask=j,blocks=len(axis(j)[0]),types=Counter(t for v,t in axis(j)[2].values()))for j in range(8)]
    examples=[]
    for q in (1,2,3,4,5,8,16,32):
        m=Penultimate(tuple(i%8 for i in range(q)))
        a=fixed(m)
        examples.append(dict(copies=q,states=m.size,number_of_shuffles=len(a),words=a if q<=5 else [],
                             simulated=test(m,q)))
    return dict(axes=report,examples=examples)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('q',nargs='?',default=3,type=int)
    p.add_argument('--masks',type=int,nargs='+')
    a=p.parse_args()
    m=Penultimate(a.masks if a.masks else (0,)*a.q)
    print('q =',m.q,'codes =',m.size,'bits =',(m.size-1).bit_length(),'width =',2**m.q-1)
    print('same local histories, distinct final codes =',fixed(m))
