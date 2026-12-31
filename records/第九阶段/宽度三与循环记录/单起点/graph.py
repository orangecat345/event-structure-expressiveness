"""House the 5-dimensional inference in two small bitset computations.

Bit g in a Python int stands for labelled digraph g. Distinct from the bits
of g itself, which stand for directed arrows. The empty graph has index 0.
"""
from facts import *
from math import comb

K4=(84,84,84,83,81) # lower bound indexed by number of strong origins

def refined(a):
    best=0
    for i,j in edges(4):
        d=sum(a[i,k]for k in range(4)if k!=i)
        k,l=sorted(set(range(4))-{i,j})
        tail=a[k,l]+a[l,k]
        inside=27 if a[j,k] or a[j,l] else 29
        best=max(best,(30,30,29,27)[d]+(30,29,30)[tail]+inside)
    return best

def four_digraphs(prices=PRICES):
    counts=Counter()
    for g in range(1<<12):
        a=bits(g,4)
        c=refined(a)
        tail=max(prices[sub(a,s)]for s in combinations(range(4),3))
        demand(c>=84 and c+tail+prices[0]>=243,'four-graph exception',g,c,tail)
        counts[c,tail]+=1
    return [[p,q,n]for (p,q),n in sorted(counts.items())]

def five_digraphs(prices=PRICES):
    # All 2^20 graphs at once. Build edge indicators by repeating zero/one
    # blocks of length 2^position. The counts check the bit conventions.
    ALL=(1<<(1<<20))-1
    contains={}
    for h,e in enumerate(reversed(edges(5))):
        n=1<<h
        if h<3:
            contains[e]=int.from_bytes(bytes([(170,204,240)[h]])*(1<<17),'little')
        else:
            w=n//8
            contains[e]=int.from_bytes((bytes(w)+b'\xff'*w)*((1<<16)//w),'little')
        demand(contains[e].bit_count()==1<<19 and (contains[e]>>n)&1)
    def restrict(rules):
        f=ALL
        for edge,want in rules:f&=contains[edge]if want else ~contains[edge]
        return f
    degrees=[]
    for i in range(5):
        d=[0]*5
        for pattern in product([0,1],repeat=4):
            es=[(i,j)for j in range(5)if i!=j]
            d[sum(pattern)]|=restrict(zip(es,pattern))
        demand([m.bit_count()for m in d]==[comb(4,n)<<16 for n in range(5)])
        degrees.append(d)
    lo=[min(prices[v]for v in range(64)if g&v==g)for g in range(64)]
    good=0
    for i,j in edges(5):
        s=tuple(k for k in range(5)if k!=i and k!=j)
        no_out=restrict([((j,k),0)for k in s])
        # Classify by the two remaining contributions; sum them only at
        # the end. No assumption that prices are graph-monotone.
        types={}
        for g in range(64):
            h=restrict((((s[u],s[v]),value)for (u,v),value in bits(g,3).items()))
            for score,hits in [(prices[g]+lo[g],h&no_out),(prices[g]+81,h&~no_out)]:
                types[score]=types.get(score,0)|hits
        demand(sum(y.bit_count()for y in types.values())==1<<20)
        for score,y in types.items():
            for n,z in enumerate(degrees[i]):
                if K4[n]+score>=243:good|=y&z
    demand(good==ALL-1,'uncovered labelled graphs', (ALL^good).bit_count())
    return good.bit_count()

if __name__=='__main__':
    print('counts (C,tail,multiplicity)',four_digraphs())
    print('graphs covered by first test',five_digraphs())
