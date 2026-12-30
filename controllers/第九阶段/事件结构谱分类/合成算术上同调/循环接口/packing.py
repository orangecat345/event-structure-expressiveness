"""Independent compatibility, witness and packing checks for the cyclic observer."""
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
import cyclic as C
from cyclic import FULL,H,FREE,need,bits,powers
import returns

def formula_pair(U,X,Y,S=0,J=0):
    x,p=X;y,q=Y
    return not ((x^y)&J or (p^q)&S) and bool(p&~q)==bool(q&~p) and (
        x|U[p&~q])==(y|U[q&~p])

def words(tab,c,d,S=0,J=0):
    """A common distinguishing continuation, if there is one."""
    def output(c):
        t,f,_=tab[c];return t,f,c[1]&S,c[0]&J
    if output(c)!=output(d):return ()
    path=[]
    for b in bits(c[1]&d[1]):
        j=b.bit_length()+3
        path.append(j);c=tab[c][2][j];d=tab[d][2][j]
    if output(c)!=output(d):return tuple(path)
    for a in bits(tab[c][0]):
        j=a.bit_length()-1
        path.append(j);c=tab[c][2][j];d=tab[d][2][j]
    if output(c)!=output(d):return tuple(path)
    return None

@lru_cache(None)
def check_relation(R):
    names,tab,_=C.structure(R)
    U=returns.unions([H[i]for i in C.split(R,0)[0]])
    # Greatest stable relation on pairs with common actions. No suffix bound.
    P={p for p in combinations(sorted(tab),2)if tab[p[0]][:2]==tab[p[1]][:2]}
    passes=0
    while True:
        def stable(c,d):
            a=tab[c][2];b=tab[d][2]
            return all(a[k]==b[k] or (min(a[k],b[k]),max(a[k],b[k]))in P
                       for k in a.keys()&b.keys())
        N={p for p in P if stable(*p)}
        if P==N:break
        P=N;passes+=1
    longest=total=0
    for c,d in combinations(sorted(tab),2):
        w=words(tab,c,d)
        need(formula_pair(U,c,d)==((c,d)in P)==(w is None),'suffix disagreement')
        total+=1
        if w is not None:longest=max(longest,len(w))
    # Adding raw status bits only filters this relation at time zero.
    masks=defaultdict(list)
    for a,b in sorted(P):masks[a].append((b,a[0]^b[0],a[1]^b[1]))
    return masks,dict(cuts=len(tab),pairs=total,compatible=len(P),passes=passes,longest=longest)

def pile(R,S,J):
    """Build a packing from named subsets rather than the cost polynomial."""
    labels,v,r=C.split(R,S)
    stacks=[]
    for i in range(4):
        z=[0]
        for a,t in enumerate(labels):
            if i==t and not S>>a&1:z.append(z[-1]|(1<<a))
        stacks.append(z)
    anchors=[a|b|c|d for a,b,c,d in product(*stacks)if d==stacks[3][-1]or
             sum(bool(x)for x in (a,b,c))<2]
    tab=C.structure(R)[1]
    # A type i is eligible if its own positive hidden stack can coexist with X=i.
    out=set()
    for p in powers(S):
        out.update((0,p|z)for z in anchors)
        out.update((x,p)for x in range(1,8)if (x,p) in tab)
        free=[]
        for i in range(3):
            if (FREE[i],p)not in tab:continue
            if FREE[i]&J:out.update((FREE[i],p|z)for z in stacks[i][1:])
            else:free.append(i)
        if free and not stacks[-1][-1]and any(len(z)==1 for z in stacks[:3]):
            i=max(free,key=lambda i:len(stacks[i]))
            out.update((FREE[i],p|z)for z in stacks[i][1:])
    return out

def verify_pile(R,S,J):
    out=pile(R,S,J);tab=C.structure(R)[1]
    masks,_=check_relation(R)
    for c in out:
        need(c in tab and not any(b in out and not x&J and not y&S
             for b,x,y in masks.get(c,())),'unseparated packing')
    bonus=2 if R==FULL and not S else 0
    need(len(out)+bonus==C.formula(R,S,J)['price'] and
         len(out)+2*bonus==C.formula(R,S,J,True)['price'],'lower price')
    return len(out)

def landscape():
    prices=[C.formula(S=s)['price']for s in range(256)]
    data=[]
    for k in range(9):
        obs=Counter(prices[s]for s in range(256)if s.bit_count()==k)
        data.append(dict(count=k,minimum=min(obs),maximum=max(obs),
                         histogram=dict(sorted(obs.items()))))
    neg=pos=None;sgn=Counter()
    for s in range(256):
        for i in bits(255^s):need(prices[s|i]>=prices[s],'monotonicity')
        for i,j in combinations(bits(255^s),2):
            a,b,c,d=[prices[t] for t in (s,s|i,s|j,s|i|j)]
            g=d-b-c+a
            sg='zero'if g==0 else 'positive'if g>0 else 'negative'
            sgn[sg]+=1
            z=dict(S=s,i=i,j=j,prices=[a,b,c,d],mixed=g)
            if g>0 and not pos:pos=z
            if g<0 and not neg:neg=z
    need(neg and pos,'mixed signs')
    return dict(histograms=data,one_example_each=[pos,neg],faces=dict(sgn))
