from itertools import product, permutations,combinations
from math import prod
from fractions import Fraction as Q
from functools import lru_cache
def groups(net):
    return sorted({x[:2]for edge in net for x in edge})
def dual(net):
    return sorted({x for edge in net for x in edge})
def extensions(net):
    gr=groups(net)
    opts=[(b,i,j)for b,i in gr for j in range(b)]
    for b in [2,3]:
        for i in range(len(gr),len(gr)+2):opts.extend((b,i,j)for j in range(b))
    for a in [*[(x,)for x in opts],*combinations(opts,2)]:
        if len(a)==2 and a[0][:2]==a[1][:2]and a[0][0]==2:continue
        if len(a)==2 and a[0][1]==a[1][1]and a[0][0]!=a[1][0]:continue
        if all(not(set(e)<=set(a)or set(e)>=set(a))for e in net):yield a
def relabel(seq):
    d={};c={}
    def put(a):
        b,i,j=a
        ids=d.setdefault((b,i),len(d))
        loc=c.setdefault((b,i),{})
        return (b,ids,loc.setdefault(j,len(loc)))
    return tuple(tuple(put(x)for x in e)for e in seq)
def normalize(net):
    return min(relabel(w)for row in permutations(net)for w in product(*[permutations(e)for e in row]))
def reps(net):
    return any(len(set(x[:2] for x in v))==len(set(v))for v in product(*net))
def signed(net):
    ans=Q(0)
    for k in range(1,1<<len(net)):
        req=set(x for j,e in enumerate(net)if k>>j&1 for x in e)
        pieces=[tuple(set(e)-req)for j,e in enumerate(net)if not k>>j&1]
        best=Q(0)
        for hit in product(*pieces):
            mark=req|set(hit)
            seen=set(x[:2]for x in mark)
            x=prod(Q(2**b,2**(b-1)+1) for b,i in seen)/2**len(mark)
            best=max(best,x)
        ans+=best
    return ans
@lru_cache(None)
def more(n):
    if n==0:return {()}
    return {normalize(net+(e,))for net in more(n-1)for e in extensions(net)}
def show():
    for n in (1,2,3):
        l=more(n)
        a=sorted((signed(z),reps(z),z)for z in l)
        print(n,len(l),sum(v<1 for v,r,z in a),sum(v<1 and not r for v,r,z in a))
        for v,r,z in a[:5]:print(v,r,z)
        for v,r,z in a:
            if not r and v<1:print('bad',v,z)


from collections import defaultdict
def simplify(net):
    g=sorted(groups(net),key=lambda a:a[1])
    dims=[];A=[];offset=0
    for b,i in g:
        A.append(((1<<b)-1)<<offset)
        dims.append(offset);offset+=b
    V=[sum(1<<(dims[i]+j)for b,i,j in e)for e in net]
    return offset,A,V
def select(n,H,filters,cut=lambda k:True):
    pools=defaultdict(list)
    for x in range(1<<n):
        flags=sum(1<<i for i,v in enumerate(filters)if v&x==v)
        if cut(flags):pools[flags].append(x)
    good=[not any(x&a==a for a in H)for x in range(1<<n)]
    chosen=[]
    for key,items in pools.items():
        def greedy(order):
            w=[]
            for v in order:
                if all(good[v^u]for u in w):w.append(v)
            return w
        chosen+=max([greedy(o)for o in (items,items[::-1],sorted(items,key=int.bit_count),sorted(items,key=lambda z:-z.bit_count()))],key=len)
    return chosen
def goal(net):
    return prod(1+2**(b-1) for b,i in groups(net))
def weak(net):
    n,A,V=simplify(net)
    return Q(len(select(n,A,V+A,lambda z:z%(1<<len(V)))),goal(net))
def joint(net):
    n,A,V=simplify(net)
    H=A+[x+(1<<n)for x in V]
    return Q(len(select(n+1,H,H)),2*goal(net))
def compact(z):return ''.join(str(b)for b,i in sorted(groups(z),key=lambda u:u[1]))+' '+','.join(''.join(chr(65+3*x[1]+x[2])for x in e)for e in z)

def need(b,*reason):
    if not b:raise ValueError(*reason)
def cases():
    # Search the star of the extra vertex meeting a disjoint partition.
    # Individual claims only use injective lists of missing masks.
    summary=[];exceptions=[]
    for k in (1,2,3):
        rows=sorted(more(k))
        low=[z for z in rows if signed(z)<1]
        rest={z for z in low if weak(z)<1}
        hard=[z for z in sorted(rest)if not reps(z)]
        for z in hard:
            need(joint(z)>=1)
            exceptions.append([compact(z),str(joint(z))])
        summary.append([k,len(rows),len(low),len(rest),len(hard)])
    need(summary==[[1,6,6,6,0],[2,52,23,15,0],[3,464,26,5,1]])
    out=set()
    for z in sorted(rest):
        for e in extensions(z):
            if all(normalize(s+(e,))in rest for s in combinations(z,2)):
                out.add(normalize(z+(e,)))
    need(len(out)==2 and all(weak(z)>=1 for z in out))
    return dict(cases=summary,remaining=[compact(z)for z in sorted(rest)],
        joint=exceptions,four=[[compact(z),str(weak(z))]for z in sorted(out)])
def gadget():
    h=[7,26,28]
    base=select(5,h,h)
    need(len(base)>=17)
    levels=[]
    for s in range(1,32):
        if s.bit_count()>2:continue
        def fixed(on,off):
            return select(5,h,[on,off]+h,lambda i:i&1 and not i&2)
        full=len(select(5,h,[s]+h,lambda i:i&1))
        zero=0
        if s.bit_count()==1:
            zero=len(select(5,h,[s]+h,lambda i:not i&1))
        else:
            a=s&-s;b=s^a
            zero=min(len(fixed(a,b)),len(fixed(b,a)))
        need(full>=(12 if s.bit_count()==1 else 8)and zero>=(10 if s.bit_count()==1 else 5))
        net=h+[s+32]
        whole=select(6,net,net)
        need(len(whole)>=28)
        levels.append([s,full,zero,len(whole)])
    pairs=[(x,y)for x,y in combinations(range(32),2)if x.bit_count()==y.bit_count()==2]
    ans=[len(select(5,h,[x,y]+h,lambda i:i%4))for x,y in pairs]
    need(min(ans)>=11)
    return dict(H=h,chosen=base,one=levels,two=[len(pairs),min(ans)])
if __name__=='__main__':print(cases());print(gadget())
