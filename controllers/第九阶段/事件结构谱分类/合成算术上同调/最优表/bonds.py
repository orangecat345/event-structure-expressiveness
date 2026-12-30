"""Lower bound for joint refinements of arbitrary optimal 50-state covers.
Uses only cuts X=0 or Y=0, so every optimal extension is covered.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
from pair import single,C,need
import json
# Actual pending masks in a,b,c,d order. Two simultaneous endpoint alignments.
END={8:(0x38,0xa3),10:(0x5c,0x32),16:(0x5c,0xc7),19:(0xcd,0xa3)}
ROUTE={
  17:((0x7c,0xe7),{8:('b0','d0'),16:('c1',)}),
  20:((0xdd,0xb3),{10:('a0','d1'),19:('c0',)}),
  26:((0x3c,0xa7),{8:('b0',)}),
  28:((0x78,0xe3),{8:('d0',)}),
  30:((0x5d,0x33),{10:('a0',)}),
  32:((0xdc,0xb2),{10:('d1',)})}
KINDS=((8,19),(10,16))
SIGN={t:(i,s)for i,g in enumerate(KINDS)for s,t in enumerate(g)}
def geometry():
    keys,pos,O,T,B=single()
    names,cuts,_=C.structure(C.FULL)
    def colors(y,x=0):return {i for i,g in B.items()if pos[x,y]in g}
    # Strong connectivity from and to reset even for the named cuts.
    for reverse in (False,True):
        E=defaultdict(set)
        for a,(_,_,ts)in cuts.items():
            for z in ts.values():
                i,j=(z,a)if reverse else (a,z)
                E[i].add(j)
        queue=[(0,0)]
        for v in queue:queue.extend(x for x in E[v] if x not in queue)
        need(len(queue)==len(cuts),'not strongly connected')
    private=set()
    for x,y in cuts:
        if x and y:continue
        g=colors(y,x)
        if len(g)==1:private.update(g)
    need(private==set(B),'missing private representatives in permanent subsystem')
    for w,k in KINDS:
        t,=set(END[w])&set(END[k])
        need(colors(t)=={w,k},'conflict split')
        a,b=[next(y for y in END[h]if y!=t)for h in (w,k)]
        need(colors(a)=={w}and colors(b)=={k},'split partners must be private')
        qa=(0,a);qb=(0,b)
        for j in range(8):
            if (a&b)>>j&1:qa=cuts[qa][2][4+j];qb=cuts[qb][2][4+j]
        need(cuts[qa][:2]!=cuts[qb][:2],'partners not distinguishable')
    for i,(pair,routes) in ROUTE.items():
        need(all(colors(y)=={i}for y in pair),'nonprivate source pair')
        for t,word in routes.items():
            z=[(0,y)for y in pair]
            for a in word:z=[cuts[q][2][names.index(a)]for q in z]
            need(z==[(0,y)for y in END[t]],'false implication')
    need(set(END).isdisjoint(ROUTE)and len(B)==50,'groups')
    return dict(private=len(private),auxiliary=len(private-set(END)-set(ROUTE)),
        names=names,routes=ROUTE,terminal=END)

def conflict(x,y,mat):
    return any((a,b)in mat and mat[a,b]!=(s^t) for a,s in x for b,t in y)

def active(mask):
    return [i for z,i in enumerate(ROUTE) if not (mask>>z&1)]
def obligations(mask):
    ps=active(mask)
    ts={t for i in ps for t in ROUTE[i][1]}
    dual=[a for a,g in enumerate(KINDS)if set(g)<=ts]
    groups={i:[SIGN[t]for t in ROUTE[i][1]if SIGN[t][0] in dual]for i in ps}
    terms={t:[SIGN[t]]for t in ts if SIGN[t][0] in dual}
    return groups,terms,dual

@lru_cache(None)
def cost(m,n):
    P,U,X=obligations(m)
    Q,V,Y=obligations(n)
    pairs=list(product(X,Y))
    def test(bits):
        mat=dict(zip(pairs,bits))
        # A source bond remains one bond at a double split with the other side.
        # All its routes must prescribe the same orientation of the other side.
        for r in P.values():
            for b in Y:
                if len({s^mat[a,b] for a,s in r})>1:return None
        for r in Q.values():
            for a in X:
                if len({t^mat[a,b] for b,t in r})>1:return None
        def conflicts(A,B):return sum(conflict(x,y,mat)for x,y in product(A.values(),B.values()))
        return (conflicts(P,Q),conflicts(P,V)+conflicts(U,Q))
    r=[s for b in product((0,1),repeat=len(pairs))if (s:=test(b))is not None]
    need(r,'empty relation cases')
    return min(2*a+b for a,b in r)

def corners():
    # Coordinates 0 and 0 are the two preimages of the marked split.
    # A code through 00 cannot project to both full pairs when signs disagree.
    pts=list(product((0,1),repeat=2))
    allowed=[set(g) for i in range(1,5)for g in combinations(pts,i)
       if (0,0)not in g or len(set(x for x,y in g))==1 or len(set(y for x,y in g))==1]
    edges=[{x,y}for x,y in combinations(pts,2)if sum(a!=b for a,b in zip(x,y))==1]
    def fewest(needs):
        return next(i for i in range(1,5)if any(all(any(a<=b for b in g)for a in needs)
                  for g in combinations(allowed,i)))
    first=fewest(edges)
    second=fewest([e for e in edges if len({x for x,y in e})==1])
    need((first,second)==(3,2),'corners')
    return dict(precursor_precursor=first,precursor_terminal=second)
def lower(q=3):
    need(q==3,'triple case')
    cases=Counter()
    for c in range(3):
        for omit in combinations(range(6*q),c):
            d=[0]*q
            for t in omit:d[t//6]|=1<<(t%6)
            base=50**q
            free=1
            for t in d:free*=50-t.bit_count()
            charge=sum(cost(d[i],d[j]) for i,j in combinations(range(q),2))
            # Use only the 40 untouched positions for the third axis.
            score=base+(base-free)+40*charge
            cases[c,score]+=1
    three=2*50**3-49**3
    totals={c:min(v for t,v in cases if t==c)for c in range(3)}
    totals[3]=three
    need(min(totals.values())>2**17,'gap not certified')
    return dict(minimum=min(totals.values()),bounds=totals,
                cases=sorted([c,v,n]for (c,v),n in cases.items()))
def audit():
    return dict(geometry=geometry(),corners=corners(),paired_cost=cost(0,0),triple=lower())
if __name__=='__main__':print(json.dumps(audit(),indent=2))
