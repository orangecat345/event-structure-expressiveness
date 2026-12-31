"""Two of the crossing-compatible masks must share an entire layer."""
from itertools import permutations,product,combinations
from collections import Counter,defaultdict
import sys
from pathlib import Path
from bench import scores,P,need
O=scores.O
B=O.B
def align(m,n):
    private=Counter((b&m).bit_length()-1 for b in B if (b&m).bit_count()==1)
    t=tuple(tuple((len(q),tuple(sorted(private[i]for i in q))) for s in range(4)
              for q in [[i for i in O.L.bits(m)if i>>(2*d)&3==s]])for d in range(4))
    shape=tuple(tuple(sorted(z))for z in t)
    src=O.code(m);target=O.code(n)
    r=None;ret=set();ties=0
    for q in O.orders(shape):
        def perm(l,j):
            return tuple(tuple(p.index(i)<<(2*j)for i in range(4))for p in O.orders(l))
        u=tuple(tuple(row[i]for i in q)for row in src)
        v=tuple(tuple(row[i]for i in q)for row in target)
        for a,b,c,d in product(*(perm(t[q[j]],j)for j in range(4))):
            def transform(seq):
                return sum(1<<(a[i]+b[j]+c[k]+d[l])for i,j,k,l in seq)
            val=transform(u)
            if r is None or r>val:r=val;ret.clear();ties=0
            if val==r:ret.add(transform(v));ties+=1
    need(O.canonical(m)==(r,24**5//ties))
    need(all(not r&x and (r|x).bit_count()==38 for x in ret))
    return r,ret
def final(masks,table):
    groups=defaultdict(set)
    totals=Counter()
    lines=table.splitlines()
    for i,(m,l)in enumerate(zip(masks,lines[1:],strict=True)):
        tag,ix,*rest=l.split()
        need(tag==b'S'and int(ix)==i)
        choices=set(map(lambda h:int(h,16),rest[8:]))
        need(len(choices)==int(rest[7]))
        for b in choices:
            need(18<=b.bit_count()<=20 and ((1<<38)-1)^b in choices)
            if b.bit_count()==20:continue
            a=sum(1<<v for k,v in enumerate(O.L.bits(m))if b>>k&1)
            k,w=align(a,m^a);groups[k].update(w)
            totals[a.bit_count()]+=1
    open_cases=[];rows=[];hist=Counter();out=[]
    for k,part in sorted(groups.items()):
        miss=0
        for x,y in combinations(sorted(part),2):
            g=sum(not (x|y)&b for b in B)
            if not g:open_cases.append((k,x,y))
            hist[g]+=1
            if not miss or g<miss:miss=g
        rows.append([k.bit_count(),len(part),miss])
        out.append(' '.join([f'{k:064x}']+[f'{x:064x}'for x in sorted(part)]))
    return dict(colors=totals,groups=len(groups),classes=Counter(k.bit_count()for k in groups),
                pairs=sum(len(z)*(len(z)-1)//2 for z in groups.values()),misses=hist,
                bins=[[list(p),q]for p,q in sorted(Counter(map(tuple,rows)).items())],aligned=out,
                open=open_cases)
if __name__=='__main__':
    from bench import cards
    r=final(cards(),(Path(__file__).parent/'evidence'/'cross.txt').read_bytes())
    print({k:v for k,v in r.items()if k not in ('bins','open','aligned','misses')})
    print(len(r['open']),min(r['misses']),max(r['misses']))
    print(r['open'][:1])
