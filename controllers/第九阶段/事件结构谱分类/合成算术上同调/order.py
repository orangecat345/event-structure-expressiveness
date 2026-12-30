"""Two copies of every support ab, ac, bc and abc.
Two exact state prices. All integer checks, no replay needs an optimizer.
"""
from itertools import permutations,combinations,product
from collections import Counter,defaultdict
from basis import bits,powers,need
from returns import box,counted,TRI,unions,star

def vec(s):return tuple(map(int,s))
def unpack(t):return tuple(vec(z)for z in t.split('/'))
# Human-readable vectors give the pending counts in order d a b c.
H=(7,3,5,6)
V=box((2,)*4)
COVER={
 43:"""
0011/1200 0012/1201 0101/1020 0102/1021 0110/1000 0111/1001
0112/1002 0120/1010 0210/1100 1021/2210 1022/2211 1122/2012
1201/2120 1202/2121 1212/2102 1220/2110 1221/2111 1222/2112
0021/1210/2100 0022/1211/2101 0121/1011/2200 0122/1012/2201
0201/1120/2010 0202/1121/2011 0211/1101/2020 0212/1102/2021
0220/1110/2000 0221/1111/2001 0222/1112/2002""",
 45:"""
0011/1000 0012/1001 0021/1010 0101/1020 0110/2002 0111/1100
0120/2012 0121/1110 0201/1120 0210/1002 0211/1200 0221/1210
1022/2011 1102/2021 1112/2101 1122/2111 1202/2121 1212/2201
1221/2210 1222/2211 0022/1011/2000 0102/1021/2010 0112/1101/2020
0122/1111/2100 0202/1121/2110 0212/1201/2120 0220/1012/2001
0222/1211/2200"""}

def blocks(n):
    groups=list(map(unpack,COVER[n].split()))
    taken=set().union(*groups)
    return groups+[(x,)for x in V if x not in taken]

def named(x,k):
    # Each group has two identities. A chain selects which one survives at size one.
    return sum((3 if v==2 else k[i]*v)<<(2*i) for i,v in enumerate(x))

U=unions([h for h in H for _ in range(2)])
def check_named(aut):
    """Dynamic programming on pairs of named cut and code. No permutation enumeration."""
    t=defaultdict(dict)
    t[255][aut['start']]=()
    transitions=0
    for m in range(255,-1,-1):
        need(t[m],'missing cut')
        for s,h in sorted(t[m].items()):
            row=aut['table'][s]
            need(U[m]==row['blocked'],'blocked mask')
            for b in bits(m):
                j=b.bit_length()-1
                q=row['next'][j//2]
                need(q is not None,'incomplete update')
                t[m^b][q]=h+(j,)
                transitions+=1
    seen=set().union(*(set(a)for a in t.values()))
    need(len(seen)==len(aut['table']),'inaccessible code')
    splits=[]
    for m,g in sorted(t.items()):
        if len(g)>1:
            a,b=sorted(g)[:2]
            need(sorted(g[a])==sorted(g[b]),'not a permutation')
            splits.append(dict(pending=m,s=a,t=b,first=g[a],second=g[b]))
    # Give an adjacent square, not just an arbitrary pair of histories.
    square=None
    for m,g in sorted(t.items(),reverse=True):
        for s,h in sorted(g.items()):
            for a,b in combinations(bits(m),2):
                i,j=a.bit_length()-1,b.bit_length()-1
                def step(r,k):return aut['table'][r]['next'][k//2]
                p=step(step(s,i),j);q=step(step(s,j),i)
                if p!=q and square is None:
                    square=dict(prefix=h,swap=[i,j],pending=m^a^b,states=[p,q])
    need(bool(square)==bool(splits),'missing adjacent witness')
    return dict(pairs=sum(map(len,t.values())),edges=transitions,split=splits,square=square)

def realizations():
    res={}
    for n in sorted(COVER):
        aut=counted(H,(2,)*4,blocks(n))
        trace=check_named(aut)
        need(aut['states']==n and len(aut['repeated'])==(2 if n==43 else 0)
             and len(trace['split'])==(8 if n==43 else 0),'counted and named examples')
        res[str(n)]=dict(automaton=aut,named=trace)
    return res

def charts():
    """Verify the overlap graph and uniform transport used in both lower bounds."""
    edge={(x,y)for x,y in combinations(V,2)
          if x[0]<y[0] and sum(a>b for a,b in zip(x[1:],y[1:]))>=2}
    keys=list(product((1,2),repeat=4))
    for k in keys:
        p={x:named(x,k)for x in V}
        need(len(set(p.values()))==len(V),'chain embedding')
        for x,y in combinations(V,2):
            a,b=p[x],p[y]
            need((U[a&~b]==U[b&~a])==((x,y)in edge),'compatibility')
    shifts=set()
    for x,y in sorted(edge):
        for i,(a,b) in enumerate(zip(x,y)):
            if not a or not b:continue
            def dec(v):return v[:i]+(v[i]-1,)+v[i+1:]
            u,v=dec(x),dec(y)
            need((u,v)in edge,'transport')
            shifts.add(((x,y),(u,v)))
            image=set()
            for k in keys:
                l=k if a==b else k[:i]+(3-k[i],)+k[i+1:]
                image.add(l)
                c=named(x,k)^named(u,l)
                need(c==named(y,k)^named(v,l) and c.bit_count()==1
                     and c&named(x,k) and c&named(y,k),'not a common action')
            need(len(image)==len(keys),'nonuniform')
    triangles={(x,y,z)for x,y in edge for z in V if (y,z)in edge and(x,z)in edge}
    need(len(edge)==567 and len(triangles)==367,'overlap graph')
    return edge,shifts,triangles

# Certificate for history-dependent codes. We use three times the state count.
# All distinct simultaneous permutations of a,b,c are included for each line.
# v x : C_x >= 1
# u p : D_p - J_p >= 0
# d p q : J_q - J_p >= 0 (q follows a common return)
# r p z : C_z - D_p + J_p >= 1 for an endpoint z of p
DUAL="""
3 v 0000
3 v 0001
3 v 0002
2 v 0011
2 v 0012
2 v 0111
2 v 0112
1 v 1000
1 v 1001
1 v 1002
1 v 1011
1 v 1012
1 v 1111
1 v 1112
1 v 1122
2 v 1222
1 v 2011
3 v 2022
1 v 2111
3 v 2122
3 v 2222
2 u 0022/1011
1 u 1012/2101
1 u 1012/2201
2 d 1022/2011 0022/1011
1 d 1022/2111 1012/2101
2 r 1022/2211 1022
1 d 1022/2211 1012/2201
2 u 1111/2001
2 u 1111/2002
1 r 1112/2011 1112
1 d 1112/2011 1111/2010
1 r 1112/2021 2021
1 d 1112/2021 1111/2020
2 d 1122/2111 1022/2011
1 r 1122/2211 1122
1 r 1122/2211 2211
2 d 1122/2211 1022/2111
2 r 1222/2112 2112
2 d 1222/2112 1221/2111"""

def dual(t=DUAL):
    E,F,T=charts()
    C=Counter();D=Counter();J=Counter()
    rhs=0;rows=0
    for line in t.strip().splitlines():
        w,op,*items=line.split()
        w=int(w)
        need(op in ('v','u','d','r') and w>0,'invalid inequality')
        def orbit():
            for s in permutations((1,2,3)):
                def perm(x):return tuple(x[i] for i in (0,)+s)
                yield tuple(tuple(perm(x)for x in unpack(y))for y in items)
        for item in set(orbit()):
            rows+=1
            p=item[0]
            if op=='v':
                (x,)=p
                need(x in V and len(item)==1,'vertex')
                C[x]+=w;rhs+=w
                continue
            need(p in E,'pair')
            if op=='u':
                need(len(item)==1,'intersection')
                D[p]+=w;J[p]-=w
            if op=='d':
                _,q=item
                need((p,q)in F,'unsupported implication')
                J[q]+=w;J[p]-=w
            if op=='r':
                _,(x,)=item
                need(x in p,'not an endpoint')
                C[x]+=w;D[p]-=w;J[p]+=w;rhs+=w
    need(max(J.values())<=0,'uncancelled overlap')
    groups=[(x,)for x in V]+sorted(E)+sorted(T)
    coef=Counter(sum(C[x]for x in t)+sum(D[p]for p in combinations(t,2))for t in groups)
    need(max(coef)<=3 and rhs==127,'dual failed')
    return dict(cuts=len(V),pairs=len(E),moves=len(F),triples=len(T),inequalities=rows,
                coefficients=dict(sorted(coef.items())),rhs=rhs,scale=3,ceiling=(rhs+2)//3)
