"""Census by distinct guard graphs of unlabelled edge-unique rooted trees."""
from functools import lru_cache
from itertools import combinations
from collections import Counter


@lru_cache(None)
def shapes(n,depth):
    # A canonical subtree is a sorted tuple of its child subtrees.
    if n==0:return ((),)
    if depth==0:return ()
    options=sorted((part,j+1) for j in range(n) for part in shapes(j,depth-1))
    def choose(i,left,row):
        if left==0:
            yield row
            return
        for k in range(i,len(options)):
            part,cost=options[k]
            if cost<=left:yield from choose(k,left-cost,row+(part,))
    return tuple(choose(0,n,()))


def nodes(shape):
    parent=[-1]
    history=[0]
    def visit(tree,u):
        for child in tree:
            j=len(history)
            parent.append(u)
            history.append(history[u] | (1<<(j-1)))
            visit(child,j)
    visit(shape,0)
    return parent,history


def graphs(shape):
    parent,history=nodes(shape)
    n=len(history)-1
    pairs=list(combinations(range(n+1),2))
    bit={e:1<<j for j,e in enumerate(pairs)}
    groups=[]
    for event,source in enumerate(parent[1:]):
        fresh=[(history[v]^history[source],bit[tuple(sorted((v,source)))])
               for v in range(n+1) if not history[v]>>event&1 and v!=source]
        rows={sum(val for diff,val in fresh if not mask&diff) for mask in range(1<<n)
              if not mask>>event&1}
        groups.append(rows)
    G={0}
    for rows in sorted(groups,key=len):G={a|b for a in G for b in rows}
    return G


@lru_cache(None)
def graph_tests(n):
    pairs=list(combinations(range(n+1),2))
    def induced(vertices):
        return sum(1<<i for i,(x,y) in enumerate(pairs) if x in vertices and y in vertices)
    tests=[]
    for s in range(5,n+2,2):
        for V in combinations(range(n+1),s):
            m=induced(V)
            tests.append((m,s,tuple(m^induced([x for x in V if x!=v]) for v in V)))
    return tests


def obstruction(n,g):
    for mask,s,inc in graph_tests(n):
        h=g&mask
        if h.bit_count()!=s:h^=mask
        if h.bit_count()==s and all((a&h).bit_count()==2 for a in inc):
            # Five vertices have to form one cycle. Seven may also split 3+4.
            start=inc[0]
            reach=start
            for _ in range(s):
                for a in inc:
                    if a&h&reach:reach|=a
            if reach==mask:return s
    return 0


def clique_coloring(n,graph):
    """Branch on a partial clique. Then construct a matching colour upper bound."""
    size=n+1
    adj=[0]*size
    for idx,(a,b) in enumerate(combinations(range(size),2)):
        if graph>>idx&1:
            adj[a]|=1<<b
            adj[b]|=1<<a
    order=sorted(range(size),key=lambda i:-adj[i].bit_count())
    bound=1
    def clique(pos,possible,used):
        nonlocal bound
        bound=max(bound,used)
        for i in range(pos,size):
            if possible.bit_count()+used<=bound:return
            v=order[i]
            if possible>>v&1:
                possible^=1<<v
                clique(i+1,possible&adj[v],used+1)
    clique(0,(1<<size)-1,0)
    classes=[0]*bound
    def color(i):
        if i==size:return True
        v=order[i]
        for j in range(bound):
            if adj[v]&classes[j]:continue
            classes[j]|=1<<v
            if color(i+1):return True
            classes[j]^=1<<v
            if not classes[j]:break
        return False
    assert color(0)
    return bound


def audit(n,depth=2):
    sizes=Counter()
    perfect=Counter()
    tables=shapes(n,depth)
    for shape in tables:
        G=graphs(shape)
        for g in G:
            s=obstruction(n,g)
            sizes[s]+=1
            if s==0:perfect[clique_coloring(n,g)]+=1
    print('tree masks n',n,'depth',depth,'shapes',len(tables),'graphs by odd obstruction',
          sorted(sizes.items()),'clique=colour counts',sorted(perfect.items()),flush=True)
    return sizes


def seven():
    L=['','a','b','c','cd','e','ef','efg']
    view={'d':'e','f':'ac','g':'bc'}
    edges=set()
    for a,b in combinations(L,2):
        for e in 'abcdefg':
            if e in a+b:continue
            if set(view.get(e,''))&set(a)!=set(view.get(e,''))&set(b):continue
            if (a+e in L)!=(b+e in L):edges.add(frozenset((a,b)))
    ring=['a','c','b','e','ef']
    assert edges=={frozenset(('',x)) for x in L[1:]}|{
        frozenset((a,b)) for a,b in zip(ring,ring[1:]+ring[:1])}
    for k in range(1,13):
        colors={h:[] for h in L}
        colors['']=list(range(k))
        start=k
        for _ in range(k//2):
            for i,h in enumerate(ring):
                colors[h].extend([start+i,start+(i+2)%5])
            start+=5
        if k%2:
            for h,c in zip(ring,(0,1,0,1,2)):colors[h].append(start+c)
            start+=3
        for h in ('cd','efg'):colors[h]=colors['a'].copy()
        assert start==k+(5*k+1)//2
        assert all(len(set(row))==k for row in colors.values())
        G,U={},{}
        for w in L:
            for j,q in enumerate(colors[w]):
                for e in 'abcdefg':
                    if e in w:continue
                    t=q,e,frozenset(w)&set(view.get(e,''))
                    assert G.setdefault(t,w+e in L)==(w+e in L)
                    if w+e in L:assert U.setdefault((q,e),colors[w+e][j])==colors[w+e][j]
    print('seven events, five-cycle plus root and two pendant vertices, k=1..12')


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for n in range(1,7):assert set(audit(n,n))=={0}
    assert set(audit(7,2))=={0}
    seven()


if __name__=='__main__':check()
