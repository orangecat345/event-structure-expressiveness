"""Products of the six post-hoc option pairs in library.py.
Covers are integers with bit sum(x[i] * 4**i) set at option tuple x.
Run without arguments for a small example. No simulator required.
"""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
import argparse,json
import layers as L
from library import TABLE,REQUESTS,PRICE,need,six,names,encode
def idx(x):return sum(z<<(2*i) for i,z in enumerate(x))
def word(n,j):return ''.join(str(j>>2*i&3)for i in range(n))
def rows(n,m):return [word(n,i)for i in L.bits(m)]
def star(n):
    # 3 is the distinguished letter. The other three letters form Z/3.
    need(n>0)
    r=L.indices(idx((*a,-sum(a)%3))for a in product(range(3),repeat=n-1))
    q=L.indices(idx((3,)*i+(u,)+(3,)*(n-1-i))for i in range(n)for u in (1,2))
    return r|q

@lru_cache(None)
def permutations4():
    return tuple((u,v,*(s for s in range(4)if s not in(u,v)))for u,v in permutations(range(4),2))

def designs4():
    """The whole relabelling orbit. After choosing special and omitted
    letters, the other two can be swapped. Simultaneous negation is inert.
    Coordinate permutations give nothing new for the symmetric base.
    """
    coeff=[tuple(idx_i for idx_i in
       (x+((-sum(a*b for a,b in zip(x,k)))%3,) for x in product(range(3),repeat=3)))
       for k in product((1,2),repeat=3)]
    for assigns in product(permutations4(),repeat=4):
        s=tuple(z[0]for z in assigns)
        other=L.indices(idx(s[:i]+(u,)+s[i+1:])for i in range(4)for u in assigns[i][2:])
        (a,b,c,d)=tuple(tuple(t<<(2*i)for t in z[1:])for i,z in enumerate(assigns))
        for k in coeff:
            mask=other
            for i,j,l,r in k:mask|=1<<(a[i]+b[j]+c[l]+d[r])
            yield mask

def prices(n):
    milli=[PRICE[k]*1000 for k in TABLE]
    need(all(x.denominator==1 for x in milli))
    return [sum(int(milli[w>>2*i&3])for i in range(n))for w in range(4**n)]

def area(m):return f'{m//1000}.{m%1000:03d}'
def frontier(catalogues,price):
    hist=Counter();first={}
    for m in catalogues:
        p=[price[i]for i in L.bits(m)]
        key=(max(p),sum(p))
        hist[key]+=1
        if key not in first or m<first[key]:first[key]=m
    low=sum(price)+1;out=[]
    for a,b in sorted(hist):
        if b<low:
            out.append(dict(peak=area(a),total=area(b),designs=hist[a,b],
                     example=f'{first[a,b]:064x}',plans=rows(4,first[a,b])))
            low=b
    need([(t['peak'],t['total'],t['designs'])for t in out]==[
      ('45.864','1412.964',24),('46.998','1391.418',32),('47.124','1374.408',8)])
    return out

def check71(designs):
    """If ordered slices have sizes 17,18,18,18, AB and AC are optimal.
    Fix AB up to symmetry. ABC has >=52 distinct covered positions.
    """
    x=star(4)
    boxes=tuple(L.boxes(4));hist=Counter()
    cert=[];tried=0
    for y in designs:
        r=(x&y).bit_count()
        hist[r]+=1
        if not 17<=r<=18:continue
        for chosen in combinations(L.bits(x&y),17):
            a=L.indices(chosen)
            bc=(x|y)^a
            need(bc.bit_count()>=35)
            j=next((j for j,b in enumerate(boxes)if not b&bc),None)
            need(j is not None)
            cert.append([f'{y:064x}',f'{a:064x}',j])
            tried+=1
    need((hist[17],hist[18],tried)==(7,72,1303))
    return dict(first=f'{x:064x}',histogram=dict(hist),tried=tried,failed=cert)

def test(n,m):
    # Independent evaluation using actual strings and independent per-lane pairs.
    words=rows(n,m);selected=set()
    for case in product(sorted(REQUESTS),repeat=n):
        s=next((w for w in words if all(a in p for a,p in zip(w,case))),None)
        need(s is not None,n,case)
        selected.add(s)
    return dict(entries=len(words),requests=6**n,used=len(selected))

def analyse(witness):
    six()
    z={}
    for n in range(1,6):
        m=star(n)
        need(m.bit_count()==3**(n-1)+2*n and all(b&m for b in L.boxes(n)))
        z[str(n)]=dict(test(n,m),words=rows(n,m))
    designs=list(designs4())
    need(len(designs)==len(set(designs))==165888)
    w=sum(t<<(64*i)for i,t in enumerate(witness))
    need(w in designs and star(4)in designs)
    need(all(b&w for b in L.boxes(4)))
    # Check the orbit generator independently at the symbol-frequency level.
    for j in (0,1,2,3):
        f=[L.indices(i for i in range(256)if i>>(2*j)&3==z)for z in range(4)]
        need(all(sorted((v&a).bit_count()for a in f)==[6,9,10,10]for v in designs))
    return dict(stars=z,attained=f'{w:064x}',labelled4=len(designs),
        frontier=frontier(designs,prices(4)),five=check71(designs))

def pick(requests,mask):
    need(all(t in REQUESTS for t in requests))
    n=len(requests)
    scores=prices(n)
    good=[i for i in L.bits(mask)if all(k in t for k,t in zip(word(n,i),requests))]
    need(good)
    i=min(good,key=lambda x:(scores[x],x))
    op=[TABLE[int(c)]for c in word(n,i)]
    return dict(requests=list(requests),choice=word(n,i),columns=op,names=names(op),
        area=area(scores[i]),matches=len(good),catalogue_size=mask.bit_count())
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('pairs',nargs='*',choices=None,help='01,02,03,12,13 or 23, one per lane')
    p.add_argument('--point',type=int,choices=(1,2,3),help='four lanes only, pick from the three audited Pareto points')
    a=p.parse_args()
    req=a.pairs or ['01','02','13','23']
    need(1<=len(req)<=6,'CLI example supports 1..6 lanes')
    six()
    if a.point:
        need(len(req)==4)
        m=int(json.loads((Path(__file__).parent/'evidence'/'plans.json').read_bytes())['frontier'][a.point-1]['example'],16)
    else:m=star(len(req))
    print(json.dumps(pick(req,m),indent=2))
