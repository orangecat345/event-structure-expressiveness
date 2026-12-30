"""Local optimal support classification from the integer cut certificate.
This comparison uses neither the SAT solver nor its frozen LRAT proof.
"""
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
import json
from certificate import (V,C,P,audit,perm,rotate,name,parse,need,delete,dec,named,agrees)
bill,ties,regular,weights,fixed=audit()
regular=set(regular)
FULL=(1<<len(ties))-1
row={x:sum(1<<i for i,c in enumerate(ties)if x in c)for x in V}

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def allcontain(a):
    out=FULL
    for x in a:out&=row[x]
    return out

def imply(c):
    out=[]
    for j in range(4):
        v=tuple(dec(x,j)for x in c if x[j]==2)
        # A return of the non-designated identity stays in the same chart.
        if len(v)>1:out.append(allcontain(v))
        # The designated identity also stays if all positive counts are 1.
        if not any(x[j]==2 for x in c):
            w=delete(c,j)
            if len(w)>1:out.append(allcontain(w))
    return out
def change(g,i):
    return [allcontain(remove)for j in bits(g)if len(remove:=delete(ties[j],i))>1]
def signature(g,i):
    return tuple(sorted(tuple(x for x in ties[j]if x[i]!=1)for j in bits(g)))

def solve():
    """Branch on exact-cover rows only. Filter other necessary constraints at leaves."""
    conflicts=[]
    for c in ties:
        m=0
        for x in c:
            if x in regular:m|=row[x]
        conflicts.append(m)
    requires=list(map(imply,ties))
    remaining=[row[x]for x in sorted(regular)]
    stats=Counter()
    def visit(chosen,free,todo):
        stats['nodes']+=1
        if chosen.bit_count()>43:return
        if not todo:
            if chosen.bit_count()!=43 or any(not t&chosen for t in row.values()):return
            stats['raw']+=1
            if all(m&chosen for i in bits(chosen)for m in requires[i]):yield chosen
            return
        candidates=min((t&free for t in todo),key=int.bit_count)
        for i in bits(candidates):
            b=1<<i
            yield from visit(chosen|b,free&~conflicts[i],[t for t in todo if not t&b])
    options=list(visit(0,FULL,remaining))
    stats['same_chart']=len(options)
    valid=set(options)
    for i in range(4):
        groups=defaultdict(list)
        req={g:change(g,i)for g in options}
        for g in options:groups[signature(g,i)].append(g)
        ok={g for bucket in groups.values()for g in bucket if any(
            all(a&h for a in req[g])and all(b&g for b in req[h])for h in bucket)}
        stats['neighbor_'+str(i)]=len(ok)
        valid&=ok
    stats['final']=len(valid)
    return stats,sorted(tuple(sorted(ties[i]for i in bits(m)))for m in valid)

# A single orientation of the two paths. Erase the common identity from
# each pair. The first endpoints agree, the other two are distinguishable.
routes=[('1211/0022',2),('1202/2121',3)]
def test(patterns):
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
    from order import blocks
    original=tuple(sorted(blocks(43)))
    orbit={tuple(sorted(rotate(c,p)for c in original))for p in P}
    need(len(orbit)==3 and orbit==set(patterns),'unclassified optimal support')
    grids={tuple(sorted(tuple(x for x in c if x in regular)for c in g))for g in orbit}
    need(len(grids)==3,'regular partitions do not determine orientation')
    for g in orbit:
        restricted=[tuple(x for x in c if x in regular)for c in g]
        need(min(map(len,restricted))>0 and Counter(x for c in restricted for x in c)==Counter(regular),
             'regular partition')
        for c in ties:
            need(sum(set(b)<=set(c)for b in restricted)<=1,'diagonal contact')
    # A common chart face fixes the orientation in a neighbor, even when
    # one has to choose a different designated identity to obtain a common end.
    for i in range(4):
        need(len({tuple(sorted(tuple(x for x in c if x[i]!=1)for c in g))for g in orbit})==3,
             'ambiguous orientation on a chart face')
    n=0; examples=[]
    for k,p in product(range(16),P):
        patterns_for_p=tuple(rotate(c,p)for c in original)
        images=[]
        for src,j in routes:
            x,y=rotate(parse(src),p);i=(0,*p).index(j)
            need(x in regular and y in regular and any(x in c and y in c for c in patterns_for_p),
                 'bad split path')
            start=k if j==2 else k^(1<<i)
            a,b=named(x,start),named(y,start)
            ident=2*i+(start>>i&1)
            bit=1<<ident
            need(a&b&bit,'not a common identity')
            images.append([a,b,ident,a^bit,b^bit])
        if k==0 and p==(1,2,3):examples=images
        need(images[0][3]==images[1][3]and not agrees(images[0][4],images[1][4]),
             'no common end or competing branches compatible')
        n+=1
    return dict(regular_rows=len(regular),diagonal_cases=len(ties)*len(orbit),squares=n,
                source_pair_label_actual_partner=examples)
def align(patterns):
    """Check every possible matching across a shared face.
    Strict supersets of a projected block must themselves survive every return.
    """
    tests=facets=added=cuts=0;stats=Counter()
    for g in patterns:
        for i in range(4):
            # representative face 0 vs 1<<i; all others by within-type renaming
            by=defaultdict(list)
            for c in g:by[tuple(x for x in c if x[i]!=1)].append(c)
            for f,cells in by.items():
                if f:need(len(cells)==1,'ambiguous visible face')
            options=[]
            for match in permutations(by[()]):
                tests+=1
                if all(agrees(named(x,0),named(y,1<<i))
                       for c,d in zip(by[()],match)for x in c for y in d):
                    options.append(match)
            need(options==[tuple(by[()])],'ambiguous hidden face')
            stats[len(by[()])]+=1;facets+=1
        pool=[t for t in ties if any(set(c)<=set(t)for c in g)]
        for c in pool:
            failed=[i for i in range(4)if not any(set(delete(c,i))<=set(d)for d in pool)]
            if c in g:
                need(not failed,'false elimination')
                continue
            added+=1
            cuts+=len(failed)
            need(failed,'surviving extra support')
    return dict(face_sizes=sorted(stats.items()),matches_tested=tests,faces=facets,
                strict_extensions=added,blocking_returns=cuts)

if __name__=='__main__':
    stats,patterns=solve()
    print(json.dumps(dict(search=stats,forced=test(patterns),alignment=align(patterns)),indent=2))
