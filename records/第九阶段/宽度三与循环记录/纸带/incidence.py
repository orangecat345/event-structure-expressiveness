"""Minimal fixed comparisons for a deterministic word experiment.

All next moves of a nonempty tape are available. A state is hashable.
The answer function may depend on the final state, not on the shuffle itself.
No physical model, coverage assumption or particular code is built in.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod

def after(z,i):
    return z[:i]+(z[i]+1,)+z[i+1:]

def shuffles(z):
    return prod(comb(sum(z[:i+1]),n) for i,n in enumerate(z))

def require(x,*why):
    if not x:raise AssertionError(why)

class Study:
    def __init__(self,tapes,initial,step,read=lambda s:s):
        self.tapes=tuple(tuple(t)for t in tapes)
        self.reset=initial
        self.step=step
        self.read=read
        self.n=tuple(map(len,self.tapes))
        self.zero=tuple(0 for i in self.n)
        self.graph={}
        self.weights={self.zero:Counter({initial:1})}
        self.parent={}
        self.color={}
        self.corners={}
        self.pivots={}
        self.idles={}
        self.finals=Counter()
        self.admissions()
        self.backward()
    def enabled(self,z):
        return tuple(i for i,n in enumerate(self.n)if z[i]<n)
    def admissions(self):
        """Forward weighted reachability. Coordinates identify occurrences."""
        for z in product(*(range(n+1) for n in self.n)):
            row=self.weights[z]
            require(sum(row.values())==shuffles(z),'path counts',z)
            choices=self.enabled(z)
            for s,t in row.items():
                g=self.graph[z,s]={}
                for i in choices:
                    u=after(z,i)
                    a=self.tapes[i][z[i]]
                    c=self.step(s,i,a)
                    g[i]=(u,c)
                    self.parent.setdefault((u,c),((z,s),i))
                    self.weights.setdefault(u,Counter())[c]+=t
                if not choices:self.finals[self.read(s)]+=t
        require(sum(self.finals.values())==shuffles(self.n))
    def backward(self):
        """Each class is a complete residual map on legal suffix choices."""
        for z in reversed(sorted(self.weights)):
            row=self.weights[z]
            colors={}
            choices=self.enabled(z)
            for s in row:
                succ=self.graph[z,s]
                signature=tuple(self.color[succ[i]]for i in choices) if choices else self.read(s)
                self.color[z,s]=colors.setdefault(signature,len(colors))
                for i,j in combinations(choices,2):
                    a=self.graph[succ[i]][j]
                    b=self.graph[succ[j]][i]
                    if a==b:continue
                    p=(i,z[i]+1,j,z[j]+1)
                    q=(z,s,i,j)
                    self.corners.setdefault(p,q)
                    if self.color[a]!=self.color[b]:self.pivots.setdefault(p,q)
                    else:self.idles.setdefault(p,q)
    def trace(self,order):
        h=(self.zero,self.reset)
        for i in order:h=self.graph[h][i]
        return h
    def witness(self,p):
        """Same prefix, one adjacent swap, identical completion."""
        z,s,i,j=self.pivots[p]
        seq=[]
        h=z,s
        while h in self.parent:
            h,i0=self.parent[h]
            seq.append(i0)
        prefix=tuple(reversed(seq))
        require(self.trace(prefix)==(z,s))
        a=self.trace(prefix+(i,j))
        b=self.trace(prefix+(j,i))
        end=()
        while a[0]!=self.n:
            require(a[0]==b[0]and self.color[a]!=self.color[b])
            k=next(k for k in self.enabled(a[0])if self.color[self.graph[a][k]]!=self.color[self.graph[b][k]])
            a,b=self.graph[a][k],self.graph[b][k]
            end+=(k,)
        x=self.trace(prefix+(i,j)+end)
        y=self.trace(prefix+(j,i)+end)
        require(a==x and b==y and self.read(x[1])!=self.read(y[1]))
        return prefix,(i,j),end,self.read(x[1]),self.read(y[1])
    def orientation(self,order):
        index={}
        ptr=list(self.zero)
        for k,i in enumerate(order):
            ptr[i]+=1
            index[i,ptr[i]]=k
        require(tuple(ptr)==self.n)
        return tuple(int(index[i,r]>index[j,s])for i,r,j,s in sorted(self.pivots))
    def summary(self,with_paths=False):
        out=dict(lengths=self.n,vertices=len(self.weights),states=len(self.graph),arcs=sum(map(len,self.graph.values())),
                 total=shuffles(self.n),counts=sorted(self.finals.items()),immediate=sorted(self.corners),pivots=sorted(self.pivots))
        if with_paths:out['witnesses']=[self.witness(p)for p in out['pivots']]
        return out

def patterns(s,cap=3000000):
    """Sparse counts by the orientations of the indispensable comparisons.
    Set bit k when the higher-numbered tape precedes the lower one.
    """
    mark={}
    for bit,(i,r,j,t)in enumerate(sorted(s.pivots)):
        mark.setdefault((j,t),[]).append((i,r,1<<bit))
    weights={(s.zero,s.reset):Counter({0:1})}
    ans={}
    count=0
    for z,code in sorted(s.graph):
        h=(z,code)
        data=weights.pop(h)
        count+=len(data)
        if count>cap:raise ValueError('projected history cap')
        if z==s.n:
            for mask,w in data.items():
                require(mask not in ans or s.read(code)==ans[mask][0],'inconsistent orientation',mask)
                ans[mask]=(s.read(code), w+(ans[mask][1] if mask in ans else 0))
            continue
        for j,b in s.graph[h].items():
            tag=sum(bit for i,r,bit in mark.get((j,z[j]+1),())if z[i]<r)
            nxt=weights.setdefault(b,Counter())
            for m,w in data.items():nxt[m|tag]+=w
    require(not weights and sum(v for c,v in ans.values())==shuffles(s.n))
    check=Counter()
    for c,v in ans.values():check[c]+=v
    require(check==s.finals)
    return ans
