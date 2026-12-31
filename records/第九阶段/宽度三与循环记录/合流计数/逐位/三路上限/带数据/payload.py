"""All Pareto pairs (K,R) relevant for one independently stored input.
K counts pre-take controls. R counts controls reachable once that port
has arrived. Commands never depend on payload. Scan XOR subspaces up to
port permutation, but evaluate ALL potential data ports at each leaf.
"""
from source import *
sys.path.insert(0,str(HERE.parent))
from gap import build,board,simulate,as_cells,code,selected,B,Counter
from profiles import clean
from binary import triples
TAGS={'triple':3,'pair':2,'private':1}
def prices(n):
    need(type(n)is int and n>=1)
    return {a:((1+2**(b-1))*B(n-b),2**(b-1)*B(n-b))for a,b in TAGS.items()if b<=n}
def value(n,q):
    need(type(n)is int and type(q)is int and n>=1 and q>=1)
    return min(k+(q-1)*r for k,r in prices(n).values())
def pair(n,r,i):
    c=[code(r,u)for u in range(1<<n)]
    return len(set(c)),len({v for u,v in enumerate(c)if u>>i&1})
def bank(n,kind,i):
    a=[t for t in range(n)if t!=i]
    a=[i]+a
    b=TAGS[kind];need(1<=b<=n and 0<=i<n)
    sizes=[b]+triples(n-b)
    need(sum(sizes)==n)
    rows=[]
    for k in sizes:
        w=a[:k];a=a[k:]
        z=[1<<j for j in w]
        rows.extend(('x',x+y)for x,y in zip(z,z[1:]))
        rows.append(('x'if k==1 else'o',sum(z)))
    return rows
def estimates(n):
    a=[]
    for k,r in sorted(prices(n).values()):
        if not a or r<a[-1][1]:a.append((k,r))
    return a
def enumeration(n,wide=False):
    need(1<=n<=11, 'large catalogue: use prices(n) for the theorem')
    # A feasible design has R=B(n-1), the absolute minimum
    # on fixing a delivered port. No larger K can improve the frontier.
    N=1<<n;target=estimates(n)[-1][0]
    colors=[sum(1<<s for s in range(N)if not s>>i&1)for i in range(n)]
    ors=[v for v in range(N)if v.bit_count()in (2,3)]
    zero=[sum(1<<s for s in range(N)if s&v==v)for v in ors]
    pre=[sum(1<<j for j,v in enumerate(ors)if s&v==v)for s in range(N)]
    need(B(n-1)==estimates(n)[-1][1])
    stats=Counter();hist=Counter();witness={}
    for _,basis,size in clean(n,n if wide else 3):
        stats['orbits']+=1;stats['labelled']+=size
        if (1<<len(basis))>target:continue
        if any(not any(g>>i&1 for g in basis)for i in range(n)):continue
        base=[('x',g)for g in basis]
        dist={}
        for s in range(N):
            h=code(base,s)
            dist[h]=dist.get(h,0)|1<<s
        ob=[]
        for q in sorted({pre[s]for s in selected(dist[0]^1)},key=lambda u:(u.bit_count(),u)):
            if not any(x&q==x for x in ob):ob.append(q)
        stats['tried']+=1
        def dfs(parts,rows,open_,available):
            stats['nodes']+=1
            if not open_:
                # The same network under all label permutations can assign
                # the data lane to this minimum-R column.
                r,i=min((sum(bool(z&f)for f in parts),j) for j,z in enumerate(colors))
                key=(len(parts),r)
                hist[key]+=1
                if key not in witness:
                    net=base+[('o',ors[j])for j in rows]
                    need(key==pair(n,net,i) and simulate(n,list(as_cells(net)),True)['states']==key[0])
                    witness[key]=(i,net)
                return
            if len(parts)>=target:return
            a=min((q&available for q in open_),key=int.bit_count)
            for j in selected(a):
                available^=1<<j
                m=zero[j]
                out=[s for h in parts for s in (h&m,h&~m)if s]
                need(len(out)>len(parts))
                if len(out)<=target:dfs(out,rows+[j],[q for q in open_ if not q>>j&1],available)
        dfs(list(dist.values()),[],ob,(1<<len(ors))-1)
    front=[]
    for k,r in sorted(hist):
        if not front or r<front[-1][1]:front.append((k,r))
    need(all(all(k+(q-1)*r>=value(n,q)for q in (1,2,3,4,5)) and r>=B(n-1)for k,r in front),n,front)
    need(set(estimates(n))<=set(front),n,front,estimates(n))
    return dict(n=n,stats=dict(stats),frontier=front,histogram=[list(k)+[v]for k,v in sorted(hist.items())],
        witnesses=[(p,witness[p])for p in front])
def construction(n):
    res=[]
    need(1<=n<=14)
    for tag,kr in prices(n).items():
        rows=bank(n,tag,0)
        need(kr==pair(n,rows,0))
        s=simulate(n,list(as_cells(rows)),True)
        k,r=kr
        need(s['states']==k)
        res.append(dict(kind=tag,cells=rows,control=k,loaded=r,benchmark=[k+(q-1)*r for q in (1,2,4,256)]))
    return res
if __name__=='__main__':
    for n in map(int,sys.argv[1:]or [6,9]):
        x=enumeration(n)
        print(n,x['stats'],x['frontier'],x['histogram'])
        print([e['benchmark']for e in construction(n)])
