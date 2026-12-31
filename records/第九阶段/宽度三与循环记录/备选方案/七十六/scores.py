"""A point-pair score for uniform and nonuniform 76-point candidates.
All scores count occurrences. Multiplicities can arise after projection.
"""
from survey import E,H,F,K,need,O
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product,combinations
from pathlib import Path
import hashlib,lzma,sys,random
W=[132,-6,8,6,12]
def dist(x):
    return ((x|(x>>1))&85).bit_count()
C=[W[dist(x)]for x in range(256)]
MASKS=[sum(1<<i for i in range(256)if i>>(2*a)&3==b)for a in range(4)for b in range(4)]
D2=[sum(1<<i for i in range(256)if dist(i^j)==2)for j in range(256)]
def energy(points):
    return sum(C[i^j]for i,j in combinations(points,2))
def score(m):
    # fast path for sets (no multiplicity)
    n=m.bit_count()
    return 4*sum((D2[i]&m).bit_count()for i in O.L.bits(m))-3*sum((m&b).bit_count()**2 for b in MASKS)+6*n*(n+1)
def test():
    assert [j*W[j-1]+3*(5-j)*(W[j]if j<5 else 0)for j in range(1,6)]==[60]*5
    for x in range(1,1024):
        a=[j for j in range(5)if (x>>(2*j))&3]
        assert len(a)==((x|(x>>1))&341).bit_count()
    rng=random.Random(315778)
    for n in [0,1,2,12,54,75,76,77,90]:
        points=rng.sample(range(1024),n)
        value=0
        for j in range(0,10,2):
            for pair in combinations(range(4),2):
                m=[q%(1<<j)+(q>>(j+2)<<j)for q in points if q>>j&3 in pair]
                value+=energy(m)
                assert energy(set(m))==score(sum(1<<i for i in set(m)))
        assert value==30*n*(n-1)
def complete():
    return [E/('sweep38-'+q+'.xz')for q in ['base','big']]
def current():
    return sorted((K/'scratch'/'solve38'/'56c1115b5afd').glob('*.xz'))
def rows(files):
    for f in files:
        with lzma.open(f,'rb')as r:
            for l in r:
                a=l.split()
                if a[0]==b'W':
                    yield sum(int(x,16)<<(64*i)for i,x in enumerate(a[1:]))
def rooted():
    return [int(x.split()[0],16)for x in(F/'evidence'/'covers.txt').read_text().splitlines()]
def tally(files,cap=None):
    seen=set();raw=0
    bucket=Counter()
    for m in rows(files):
        raw+=1
        g=score(m)
        if cap is not None and g>cap:continue
        q=O.canonical(m)[0]
        if q not in seen:seen.add(q);bucket[g]+=1
        if raw%50000==0:print(raw,len(seen),'processed',flush=True)
        if O.canonical.cache_info().currsize>50000:O.canonical.cache_clear()
    return seen,raw,bucket
def extra(limit,keep=True):
    out={};counts=Counter()
    for i,m in enumerate(rooted()):
        n=38-m.bit_count();w=score(m);points=list(O.L.bits(m))
        delta=[sum(C[x^j]for j in points)for x in range(256)]
        low=w+min(delta)*n-3*n*(n-1)
        if low>limit:continue
        def walk(x,used,z,s):
            if not z:
                if s<=limit:
                    counts[i]+=1
                    if keep:
                        code=sum(1<<j for j in used if not(m>>j&1))
                        if code.bit_count()!=len(used):
                            out[tuple(sorted(points+used))]=s
                        else:out[O.canonical(m|code)[0]]=s
                return
            # Chosen positions can have duplicates. A lower bound on every
            # cross-correction is -6, including with already chosen extras.
            if s+min(delta)*z-6*len(used)*z-3*z*(z-1)>limit:return
            for j in range(x,256):
                walk(j,used+[j],z-1,s+delta[j]+sum(C[j^q]for q in used))
        walk(0,[],n,w)
    return out,counts
def dump(path,masks):
    data=''.join(f'{m:064x} {score(m)}\n'for m in sorted(masks))
    path.write_bytes(data.encode('ascii'))
def load(path):
    return [int(l.split()[0],16)for l in path.read_text().splitlines()]
def summary(files):
    test()
    print('input',len(files),flush=True)
    z,count,bucket=tally(files)
    print('input candidates',count,'canonical',len(z),'lowest',sorted(bucket.items())[:16])
    if not z:return
    low=min(bucket)
    print('min',low,'count up to 5700',sum(v for k,v in bucket.items()if k<=5700))
    cap=11400-min(5652,low)
    more,ext=extra(cap)
    print('up to',cap,'cores',sum(v for k,v in bucket.items()if k<=cap),'extended',len(more),
          sum(isinstance(p,tuple)for p in more),'multisets',flush=True)
    print('extension summary',min(more.values()),len(ext),sum(ext.values()))
    dump(K/'scratch'/'temp38.txt',z)
    small={m for m in z if score(m)<=cap}|{p for p in more if isinstance(p,int)}
    dump(K/'scratch'/'light38.txt',small)
    print('temporary files written',len(small),flush=True)
if __name__=='__main__':summary(current()if '--partial'in sys.argv else complete())
