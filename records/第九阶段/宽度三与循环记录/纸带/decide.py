"""Small exact decision trees via the adjacent-swap criterion.

All linear extensions of disjoint chains, one final output per history.
A recursion state is the set of bichromatic edges whose BOTH ends are still
possible. Only a comparison separates them. All internal nodes are allowed
to test ANY cross-chain comparison, including noncritical comparisons.
"""
from functools import lru_cache
from itertools import combinations,product
from collections import Counter
from incidence import require,shuffles
import json
def pairs(sizes):
    return [(i,a,j,b)for i,j in combinations(range(len(sizes)),2)
            for a in range(sizes[i]) for b in range(sizes[j])]

def projections(sizes,value):
    tests=pairs(sizes)
    arc=[[] for _ in sizes]
    for j,n in enumerate(sizes):
        for b in range(n):
            arc[j].append([(i,a,1<<x)for x,(i,a,u,v)in enumerate(tests)if u==j and v==b])
    seen={}
    word=[]
    z=[0]*len(sizes)
    def follow(mask):
        if len(word)==sum(sizes):
            seen[mask]=value(word)
            return
        for j,n in enumerate(sizes):
            if z[j]>=n:continue
            tag=sum(x for i,a,x in arc[j][z[j]]if z[i]<=a)
            word.append(j)
            z[j]+=1
            follow(mask|tag)
            z[j]-=1
            word.pop()
    follow(0)
    require(len(seen)==shuffles(sizes))
    return tests,seen

class Tree:
    def __init__(self,tests,seen):
        self.seen=seen
        self.tests=tests
        edges=[]
        for p in range(len(tests)):
            x=1<<p
            edges.extend((y,p)for y,c in seen.items()if not y&x and y|x in seen and seen[y|x]!=c)
        self.edges=edges
        self.all=(1<<len(edges))-1
        self.cover=[]
        self.gates={}
        for p in range(len(tests)):
            deltas=sum(1<<k for k,(m,j)in enumerate(edges)if j==p)
            if deltas:self.gates[p]=deltas
            right=sum(1<<k for k,(m,j)in enumerate(edges)if (m>>p)&1)
            self.cover.append((self.all^right^deltas,right))
        self.tried=0
        self.root=None
    def depth(self,*,critical_only=False):
        choices=sorted(self.gates) if critical_only else list(range(len(self.tests)))
        self.tried=0
        @lru_cache(maxsize=max(2048,min(120000,180000000//(len(self.edges)//7+300))))
        def decide(b,d):
            if not b:return ()
            if not d:return None
            self.tried+=1
            if d<=3 and sum(1 for x in self.gates.values()if x&b)>=(1<<d):return None
            n=b.bit_count()
            ways=[]
            cache=set()
            for i in choices:
                a,c=self.cover[i]
                a&=b;c&=b
                if b in (a,c):continue
                l,r=a.bit_count(),c.bit_count()
                switch=l<r
                if switch:a,c=c,a;l,r=r,l
                if (a,c) in cache:continue
                cache.add((a,c))
                ways.append((2*l+r,l+r,i,a,c,switch))
            for v,w,i,a,c,switch in sorted(ways):
                x=decide(a,d-1)
                if x is None:continue
                y=decide(c,d-1)
                if y is not None:
                    return (i,y,x)if switch else(i,x,y)
            return None
        low=(len(self.gates)).bit_length()
        for d in range(low,len(self.gates)+1):
            root=decide(self.all,d)
            if root is not None:
                self.root=self.audit(root,d)
                decide.cache_clear()
                return d
        raise AssertionError
    def audit(self,node,d):
        """Independently classify every input by following the returned questions."""
        def rec(br,key,paths,depth):
            require(paths)
            if not br:
                v=set(paths.values())
                require(len(v)==1,'bad leaf',key,v)
                return v.pop()
            require(depth>0)
            x,left,right=br
            return (self.tests[x],
                     rec(left,key+'0',{m:c for m,c in paths.items()if not (m>>x)&1},depth-1),
                     rec(right,key+'1',{m:c for m,c in paths.items()if (m>>x)&1},depth-1))
        return rec(node,'',self.seen,d)
    def solve(self):
        restricted=self.depth(critical_only=True)
        best=self.depth()
        return dict(words=len(self.seen),answers=len(set(self.seen.values())),
          queries=len(self.tests),pivotal=len(self.gates),edges=len(self.edges),
          fixed=len(self.gates),adaptive=best,only_critical=restricted,strategy=self.root)

def window_code(word):
    from windows import PAIRS,value
    z=[[]for _ in range(3)]
    for t,i in enumerate(word):z[i].append(t)
    flags=sum(1<<k for k,(i,j)in enumerate(PAIRS)if z[j][0]<z[i][2]and z[i][3]<z[j][1])
    return value(flags)
def windows():
    return Tree(*projections([4]*3,window_code))
if __name__=='__main__':
    t=windows()
    print(len(t.seen),len(t.edges),len(t.gates),flush=True)
    print(json.dumps(t.solve())[:300],t.tried)
