"""Direct enumeration of meet/join closed truth tables and zero-error decision trees."""
from itertools import combinations
from collections import Counter,defaultdict

def need(ok,msg):
    if not ok:raise ValueError(msg)

def bits(u):
    while u:
        x=u&-u
        yield x.bit_length()-1
        u^=x

def columns(n,i,both):
    v=1<<i
    L=[x for x in range(1<<n) if not x&v]
    for a in range(1,1<<len(L),2):
        if both and not a>>(len(L)-1):continue
        P={L[j] for j in bits(a)}
        if all(x&y in P and x|y in P for x,y in combinations(P,2)):
            yield sum(1<<x for x in P),sum(1<<(x*n+i) for x in P)

def configs(n,both):
    col=[list(columns(n,i,both)) for i in range(n)]
    N=1<<n
    dest=(1<<N)-2
    before=(1<<(N-1))-1
    def extend(j,left,out,y):
        if j==n:
            if not left and (not both or not out):
                yield tuple((y>>(n*x))%(1<<n) for x in range(N))
            return
        for z,r in col[j]:
            missing=left&~(z<<(1<<j))
            if missing&((1<<(1<<(j+1)))-1):continue
            bad=out&~z
            if both:
                # All larger event identities already present in these sets.
                t=((1<<(1<<(j+1)))-1)<<(N-(1<<(j+1)))
                if bad&t:continue
            yield from extend(j+1,missing,bad,y|r)
    yield from extend(0,dest,before,0)

def sensitivity(L):
    size=len(L[0])
    masks=[0]*len(L)
    for j in range(size):
        rows={}
        for i,c in enumerate(L):
            x=c[:j]+c[j+1:]
            if x in rows:
                masks[rows[x]]|=1<<j
                masks[i]|=1<<j
            else:rows[x]=i
    return masks

def trees(L):
    z=sensitivity(L)
    m=len(L[0])
    split=[defaultdict(int) for _ in range(m)]
    for i,W in enumerate(L):
        for j,a in enumerate(W):
            split[j][a]|=1<<i
    indices=tuple(j for j,t in enumerate(split) if len(t)>1)
    top=(1<<len(L))-1
    def query(Ls,j):
        return tuple((a,r) for a,K in split[j].items() if (r:=K&Ls))
    def plans(k):
        # For each transcript some complete row tables may force ALL
        # remaining calls to hit their input-dependent equality bound.
        cache={}
        hi={}
        def rec(Ls,used):
            if Ls&(Ls-1)==0:return True
            key=(Ls,used)
            if key in cache:return cache[key]
            free=k-used.bit_count()
            todo=set(indices).difference(bits(used))
            for i in bits(Ls):
                d=z[i]&~used
                if d.bit_count()>free:
                    cache[key]=False
                    return False
                if d.bit_count()==free:todo.intersection_update(bits(d))
                if not todo:
                    cache[key]=False
                    return False
            trials=[]
            for j in todo:
                groups=query(Ls,j)
                if len(groups)>1:
                    trials.append((max(x.bit_count() for a,x in groups),j,groups))
            for _,j,g in sorted(trials):
                if all(rec(r,used|1<<j) for _,r in sorted(g,key=lambda p:-p[1].bit_count())):
                    hi[key]=j
                    cache[key]=True
                    return True
            cache[key]=False
            return False
        yes=rec(top,0)
        if not yes:return dict(depth=k,possible=False,states=len(cache))
        depth=Counter()
        hist=Counter()
        def export(Ls,used):
            if Ls&(Ls-1)==0:
                idx=Ls.bit_length()-1
                depth[used.bit_count()]+=1
                return idx
            j=hi[Ls,used]
            hist[j]+=1
            return [j,[[a,export(v,used|1<<j)] for a,v in query(Ls,j)]]
        tree=export(top,0)
        return dict(depth=k,possible=True,states=len(cache),distribution=depth,usage=hist,tree=tree)
    start=max(map(int.bit_count,z))
    tests=[]
    for k in range(start,len(indices)+1):
        t=plans(k)
        tests.append(t)
        if t['possible']:break
    return dict(tests=tests)

def replay_tree(t,L):
    dist=Counter()
    for i,v in enumerate(L):
        p=t;asked=set()
        while not isinstance(p,int):
            row,opts=p
            need(row not in asked,'repeated probe')
            asked.add(row)
            need(len(dict(opts))==len(opts) and v[row] in dict(opts),'invalid decision')
            p=dict(opts)[v[row]]
        need(i==p,'wrong classification')
        dist[len(asked)]+=1
    return dist

def obstructions(L,M):
    # Symmetry reduces the first unknown query to 1 or 3.
    state3=next(v for v,m in zip(L,M) if m.bit_count()==8 and not m>>3&1)
    def alternatives(v):
        F={j:w[j] for w in L if sum(x!=y for x,y in zip(v,w))==1
           for j,x in enumerate(w) if x!=v[j]}
        return dict(base=v,changes=F)
    c=alternatives(state3)
    need(len(c['changes'])==8 and 3 not in c['changes'],'first query for a pair')
    demands=set([1,2,4,8,3,5,6,9,10,12])-{1}
    single=[]
    while demands:
        candidates=[(v,m) for v,m in zip(L,M) if v[1]==14 and (m&~2).bit_count()==7]
        v,m=min(candidates,key=lambda t:len(demands.intersection(bits(t[1]))))
        h=alternatives(v)
        e=set(h['changes'])-{1}
        need(len(e)==7 and not demands<=e,'no singleton obstruction')
        demands.intersection_update(e)
        single.append(h)
    return dict(first_pair=c,first_singleton=single)

def run():
    outputs={}
    for n in range(2,5):
        for b in (False,True):
            Q=list(configs(n,b))
            M=sensitivity(Q)
            need(len(set(Q))==len(Q),'duplicate truth table')
            hist=Counter(map(int.bit_count,M))
            z=max(hist)
            fixed=sum(len(set(v[j] for v in Q))>1 for j in range(1<<n))
            need(fixed==(1<<n)-2-(n if b else 0),'number of unknown rows')
            data=dict(tables=len(Q),sensitivity=hist,fixed=fixed)
            outputs[str(n)+('through' if b else 'forward')]=data
            if n==4 and b:
                r=trees(Q)['tests']
                need(len(r)==2 and not r[0]['possible'] and r[0]['depth']==8,'eight probes')
                hi=r[1]
                need(hi['depth']==9 and hi['possible'] and
                     replay_tree(hi['tree'],Q)==hi['distribution'],'nine probes')
                data.update(optimum=9,lower=obstructions(Q,M),search=r)
            else:
                need(fixed==z,'sensitivity bound')
                data.update(optimum=z,hard=Q[M.index(max(M,key=int.bit_count))])
    return outputs
