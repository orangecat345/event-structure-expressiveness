"""Exact small profiles and explicit long witnesses for the width-five table."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from math import prod
from windows import A,C,D,monitor,app,PAIRS
from probe import demo,compile_cpp,Machine,example,build
from incidence import require,patterns
def expected(r):
    ans=set()
    for i,j in PAIRS:
        k=3-i-j
        if not r[i] and not r[k]:continue
        for h in range(r[j]):
            for a,b in ((7,7),(8,9)):
                if a==7 and not (r[k] or h):continue
                left=12*r[i]+a;right=12*h+b
                ans.add((i,left,j,right)if i<j else(j,right,i,left))
    return ans
def send(path,m):
    pos=[0,0,0];s=m.start
    for i,end in path:
        require(end>=pos[i])
        while pos[i]<end:
            z=pos[i]
            a=app(path.r[i])[z]
            s=m.step(s,i,a);pos[i]+=1
    require(pos==[12*v+8 for v in path.r])
    return s
class Trace(list):
    def __init__(self,r):
        super().__init__()
        self.r=r
def triple(m,r):
    shots=0
    for i,j,k in permutations(range(3)):
        for a in range(r[j]):
            for b in range(r[k]):
                for c in range(b,r[k]):
                    p=Trace(r)
                    p.extend(((j,12*a+7),(k,12*b+7),(i,12*r[i]+8),
                              (k,12*c+7),(j,12*r[j]+8),(k,12*r[k]+8)))
                    require(send(p,m)==71788)
                    shots+=1
    require(shots==sum(r[j]*r[k]*(r[k]+1)//2 for i,j,k in permutations(range(3))))
    return shots
def run(tmp):
    exe=compile_cpp('replay.cpp',tmp)
    first=demo(tmp,3,exe);s3=first.summary(True)
    require((s3['states'],s3['arcs'],s3['pivots'],s3['counts'])==(85,148,[(1,7,2,7)],[(979,6435),(1471,6435)]))
    need={53695:577830540618646429859444700,71788:1102138881643800}
    need.update({x:224619575751696925800 for x in (53702,54049,71399)})
    second=demo(tmp,5,exe);s5=second.summary(True)
    require(second.finals==need and second.pivots.keys()==expected((1,)*3))
    require((s5['vertices'],s5['states'],s5['arcs'],len(s5['immediate']))==(9261,10045,27999,21))
    require(len(patterns(first))==2)
    profile=patterns(second)
    require(Counter(c for c,w in profile.values())=={53695:160,53702:1,54049:1,71399:1,71788:6})
    m=Machine(Path(tmp)/'5.bin')
    d=monitor(m)
    require((d['vertices'],d['edges'])==(12671,33423))
    runs=[]
    for r in [(0,0,0),(0,0,1),(0,1,1),(1,0,2),(1,2,0),(0,2,2),(1,1,2),(1,2,3),(2,2,2)]:
        s=example(m,[app(v)for v in r])
        require(s.pivots.keys()==expected(r))
        R,S,U=sorted(r,reverse=True)
        require(len(s.finals)==(5 if U else 3 if S else 1))
        require(len(s.pivots)==(4*sum(r) if U else 4*sum(r)-2 if S else 0))
        for p in s.pivots:s.witness(p)
        runs.append(dict(rounds=r,words=sum(s.finals.values()),finals=sorted(s.finals.items()),
                         pivots=len(s.pivots),observed=len(s.corners),triple=triple(m,r)))
    return dict(smaller=s3,window=s5,patterns=sorted(profile.items()),closure=d,others=runs,
                big=triple(m,(2,4,8)))
