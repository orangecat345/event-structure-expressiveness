"""Post-fire observation. Inputs are named, fresh, independently returnable.
Output is the current set of blocked registrations only. No legality monitor.
"""
from collections import Counter,defaultdict
from functools import reduce
from itertools import combinations,combinations_with_replacement,permutations,product
from math import prod
from operator import or_
from basis import need,powers,bits

def unite(L):return reduce(or_,L,0)

def unions(L):
    u=[0]
    for e in L:u.extend([x|e for x in u])
    return u

def exchange(H):
    """A pair of disjoint, nonempty subfamilies with the same union."""
    need(len(set(H))==len(H) and all(t>0 for t in H),'distinct nonempty supports')
    u=unions(H)
    for x in range(1,len(u)):
        for y in powers(x^(len(u)-1)):
            if y and u[x]==u[y]:return x,y
    return None

def lift(H,x,y):
    """Return rows of a positive integral lift and a primitive signed kernel vector."""
    u=unions(H)
    need(0<x<len(u)and 0<y<len(u)and not x&y and u[x]==u[y],'exchange')
    cols=[1<<i for i in range(len(H))]
    v=[int(bool(x&i))-int(bool(y&i)) for i in cols]
    B=[]
    for t in bits(unite(H)):
        incident=sum(i for i,e in zip(cols,H)if e&t)
        a,b=(z&incident for z in (x,y))
        row=[(b.bit_count() if i&a else a.bit_count() if i&b else 1)
             if i&incident else 0 for i in cols]
        need(all(bool(w)==bool(t&e) for w,e in zip(row,H)) and
             sum(p*q for p,q in zip(row,v))==0,'kernel')
        B.append(row)
    return B,v

def box(R):return list(product(*(range(r+1)for r in R)))
def down(x,i):return x[:i]+(x[i]-1,)+x[i+1:]
def out(H,x):return unite(e for e,k in zip(H,x)if k)

def counted(H,R,blocks):
    """Check a possibly overlapping closed cover. Build a deterministic table.
    All reachable pairs (concurrent cut, stored code) must satisfy the output law.
    """
    H=tuple(H);R=tuple(R)
    V=box(R)
    need(len(H)==len(R) and all(v>0 for v in R),'capacities')
    allowed=set(V)
    blocks=[tuple(f)for f in blocks]
    need(all(f and len(f)==len(set(f))and set(f)<=allowed for f in blocks),'shape')
    Q={x:{j for j,f in enumerate(blocks) if x in f} for x in V}
    need(all(Q.values()),'uncovered vector')
    table=[]
    for f in blocks:
        o={out(H,x) for x in f}
        need(len(o)==1,'false output')
        moves=[]
        for i in range(len(H)):
            children=[Q[down(x,i)]for x in f if x[i]]
            if not children:moves.append(None);continue
            target=set.intersection(*children)
            need(target,'inconsistent successor')
            moves.append(min(target))
        table.append(dict(members=[''.join(map(str,x)) for x in f],blocked=o.pop(),next=moves))
    init=min(Q[R])
    # The counter table need not know which representative led to a state.
    reach=defaultdict(dict)
    reach[R][init]=()
    seen=set()
    edges=0
    for x in reversed(V):
        for s,path in sorted(reach[x].items()):
            rec=table[s]
            need(s in Q[x] and rec['blocked']==out(H,x),'reachable output')
            seen.add(s)
            for i,n in enumerate(x):
                if n:
                    u=rec['next'][i]
                    need(u is not None,'missing transition')
                    reach[down(x,i)][u]=path+(i,)
                    edges+=1
    need(len(reach)==len(allowed) and len(seen)==len(table),'spurious code or missing cut')
    repeated=[dict(counts=x,codes=sorted(t),paths=[t[s]for s in sorted(t)])
              for x,t in sorted(reach.items())if len(t)>1]
    return dict(rows=H,limits=R,start=init,states=len(table),cuts=len(V),
                reachable_pairs=sum(map(len,reach.values())),edges=edges,
                repeated=repeated,table=table)

def groups(key,V):
    d=defaultdict(list)
    for x in V:d[key(x)].append(x)
    return list(d.values())

def star(H,R,c=1,detail=False):
    H=tuple(H);R=tuple(R)
    U=unite(H)
    need(H and U not in H and len(H)==len(R)and c>=1 and all(r>0 for r in R),'star inputs')
    need(exchange(H) is None,'base is reducible')
    A=box(R)
    C=[x for x in A if out(H,x)==U]
    b=[t for t in C if max(t)==1]
    score=lambda a:prod(1+r-s for s,r in zip(a,R))
    a=max(b,key=score)
    total=len(A)*(c+1)
    info=dict(base=len(A),covers=len(C),lower=total-c*len(C),
              maximizing=a,best=score(a),positive=total-c*score(a))
    h=H+(U,);r=R+(c,);V=box(r)
    # Realize the positive counter by summing the incidence columns on a.
    def pos(x):
        return tuple(sum((t+p*x[-1]) for t,p,e in zip(x,a,H) if e&i) for i in bits(U))
    P=counted(h,r,groups(pos,V))
    need(P['states']==info['positive']and not P['repeated'],'counter upper')
    if detail:info['positive_table']=P
    if c==1 or max(R)==1 or len(C)==score(a):
        if len(C)==score(a):M=P
        else:
            mates={x+(j,):tuple((p-1)%(v+1)for p,v in zip(x,R))+(j+1,)
                   for j in range(c) for x in C}
            need(len(set(mates.values()))==len(mates) and
                 not set(mates)&set(mates.values()),'matching')
            M=counted(h,r,groups(lambda x:mates.get(x,x),V))
        need(not M['repeated']and M['states']==info['lower'],'matching upper')
        info['exact']=M['states']
        if detail:info['monitor']=M
    return info

def additive(H,w,p=()):
    """p=0 denotes an unrestricted integer coordinate. Positive p denotes mod p."""
    need(len(w)==len(H) and w,'one weight per named return')
    p=tuple(p)or (0,)*len(w[0])
    need(all(len(t)==len(p)for t in w)and min(p)>=0,'group')
    def sig(x):
        z=[sum(k*m for k,m in zip(x,v))for v in zip(*w)]
        return tuple(r%q if q else r for r,q in zip(z,p))
    V=box((1,)*len(H))
    blocks=groups(sig,V)
    f=counted(H,(1,)*len(H),blocks)
    need(not f['repeated'],'additive order')
    for a,b in zip(f['table'],blocks):
        a['code']=sig(b[0])
    f.update(weights=w,moduli=p)
    return f

TRI=(3,5,6,7)
def four():
    L=TRI
    tables={}
    for t,w,p in (
      ('incidence',[(1,1,0),(1,0,1),(0,1,1),(1,1,1)],()),
      ('positive',[(1,1,0),(1,0,1),(0,1,1),(2,1,1)],()),
      ('integer',[(5,),(1,),(2,),(6,)],()),
      ('parity',[(1,0),(1,1),(2,0),(2,1)],(0,2))):
        tables[t]=additive(L,w,p)
    need([q['states']for q in tables.values()]==[16,14,13,12],'four prices')
    u=unions(L)
    for x,y in combinations(range(16),2):
        same=all(u[x^s]==u[y^s]for s in powers(x&y))
        need(same==(u[x&~y]==u[y&~x]),'suffix test')
        if not same:
            for a in tables.values():
                need(all(not {x,y}<={sum(int(b)<<i for i,b in enumerate(z))
                     for z in t['members']} for t in a['table']),'illegal merge')
    P=[7,6,5,3];Q=[x^15 for x in P]
    links=[(x,y) for x,y in combinations(range(16),2)if u[x&~y]==u[y&~x]]
    need(set(links)=={(x,y)for i,x in enumerate(P)for j,y in enumerate(Q)
                       if i==j or not i*j},'pair graph')
    mats=[t for t in permutations(range(4))if all((P[i],Q[j]) in links for i,j in enumerate(t))]
    need(len(mats)==4,'perfect matches')
    # H is an unsigned triangle. Its incidence matrix has determinant -2.
    need(exchange(L[:3]) is None and all(sum(bool(s&e) for s in L[:3])==2
         for e in bits(7)),'lift vs mod 2')
    return dict(prices={k:t['states']for k,t in tables.items()},compatible=links,
                pack=sorted(set(range(16))-set(Q)),perfect=mats,tables=tables)

def gen(L,detail=False):
    """First exact test, plus guaranteed upper and lower bounds if inconclusive."""
    need(all(isinstance(x,int)and x>=0 for x in L),'nonnegative masks')
    d=Counter(x for x in L if x)
    H=tuple(sorted(d));R=tuple(d[x]for x in H);U=unite(H)
    info=dict(supports=H,multiplicity=R,ignored=len(L)-sum(R),count_price=prod(1+i for i in R))
    ex=exchange(H)
    if not ex:
        info.update(criterion='universal-injective',exact=info['count_price'])
        if detail:info['table']=counted(H,R,[(x,)for x in box(R)])
        return info
    B,v=lift(H,*ex)
    info.update(criterion='trade',exchange=ex,positive_lift=B,kernel=v,strict_upper=info['count_price']-1)
    if H[-1]==U and exchange(H[:-1]) is None:
        out=star(H[:-1],R[:-1],R[-1],detail)
        info['star']=out
        if 'exact'in out:info['exact']=out['exact']
        else:info['interval']=[out['lower'],min(out['positive'],info['strict_upper'])]
        if H==TRI and R==(2,2,2,2):
            from order import realizations,dual
            if detail:info['tables']=realizations()
            info['exact']=dual()['ceiling'];info['erased']=45
            info.pop('interval',None)
    if detail:
        x,y=(tuple(int(bool(t>>k&1))for k in range(len(H)))for t in ex)
        info['saved_one']=counted(H,R,groups(lambda z:x if z==y else z,box(R)))
        need(info['saved_one']['states']==info['strict_upper'],'single exchange')
    return info

def audit():
    base=trades=stars=unique=inspections=0
    for g in range(1,6):
        for H in combinations(range(1,16),g):
            ex=exchange(H)
            u=unions(H)
            w=[(x,y)for x,y in combinations(range(1<<g),2)if u[x&~y]==u[y&~x]]
            need(bool(ex)==bool(w),'exchange necessity')
            if ex:
                B,v=lift(H,*ex);trades+=1
                if g<=4:gen(H,True)
            else:base+=1
            if not ex and unite(H) not in H and g<=4:
                for r in [(1,)*g]+([(2,)*g]if max(H)<8 else []):
                    for c in ((1,2,3) if max(r)==1 else (1,)):
                        h=star(H,r,c);stars+=1
                        A=[x for x in range(1<<g)if u[x]==unite(H) and
                           all(u[x^j]!=u[x]for j in bits(x))]
                        need((len(A)==1)==(h['exact']==h['positive']),'unique minimal')
                        unique+=int(len(A)==1)
    for L in combinations_with_replacement(range(8),4):
        u=unions(L)
        for x,y in combinations(range(16),2):
            need((u[x&~y]==u[y&~x])==all(u[x^t]==u[y^t]for t in powers(x&y)),
                 'common suffix')
            inspections+=1
    return dict(base=base,trades=trades,stars=stars,unique=unique,pairs=inspections)
