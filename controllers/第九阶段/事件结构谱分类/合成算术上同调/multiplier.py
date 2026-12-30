
from itertools import permutations,combinations,product
from collections import defaultdict,Counter
from fractions import Fraction
from basis import need
from order import vec,unpack
from math import ceil
from order import V,charts
def build():
    E,F,T=charts()
    G=[(x,)for x in V]+sorted(E)+sorted(T)
    W=[('v',x)for x in V]+[('d',x,y)for x,y in sorted(F)]
    return G,W
def perm(p,x):return tuple(x[i]for i in (0,)+p)
def cp(p,g):return tuple(perm(p,x)for x in g)
P=list(permutations((1,2,3)))
def orbit(u):
    if u[0]=='v':return sorted({('v',perm(p,u[1])) for p in P})
    if u[0]=='d':return sorted({('d',cp(p,u[1]),cp(p,u[2])) for p in P})
    return sorted({cp(p,u)for p in P})

# Integer optimum certificates for the symmetric projection with pair constraints.
# Each orbit is included once per distinct simultaneous a,b,c permutation.
FLOOR="""594 90
69 d 0012/1001 0011/1000
42 d 0012/1101 0011/1100
420 d 0012/2201 0011/2200
72 d 0022/1211 0012/1201
144 d 0022/2201 0021/2200
72 d 0022/2211 0012/2201
234 d 0112/1001 0111/1000
138 d 0112/1002 0111/1001
138 d 0112/1010 0102/1000
15 d 0112/1011 0102/1001
282 d 0112/1011 0111/1010
138 d 0112/1020 0102/1010
282 d 0112/1021 0111/1020
189 d 0112/2011 0111/2010
486 d 0112/2021 0111/2020
138 d 0122/1002 0121/1001
117 d 0122/1011 0112/1001
180 d 0122/1101 0022/1001
162 d 0122/1111 0022/1011
117 d 0122/1111 0112/1101
138 d 0122/1200 0022/1100
216 d 0122/1211 0112/1201
54 d 0122/2002 0121/2001
27 d 0122/2011 0112/2001
351 d 0122/2012 0112/2002
135 d 0122/2012 0121/2011
54 d 0122/2101 0022/2001
54 d 0122/2200 0022/2100
532 d 0122/2201 0121/2200
486 d 0122/2211 0022/2111
108 d 0222/2002 0221/2001
54 d 0222/2011 0212/2001
108 d 0222/2012 0212/2002
108 d 0222/2112 0221/2111
54 d 1011/2100 0011/1100
192 d 1012/2001 0012/1001
220 d 1012/2201 0012/1201
31 d 1012/2201 1011/2200
162 d 1022/2001 0022/1001
81 d 1022/2011 1012/2001
162 d 1022/2101 0022/1101
334 d 1022/2201 0022/1201
260 d 1022/2201 1021/2200
297 d 1022/2211 1012/2201
216 d 1112/2001 1111/2000
111 d 1112/2011 1102/2001
419 d 1112/2011 1111/2010
22 d 1112/2021 0112/1021
743 d 1112/2021 1111/2020
81 d 1122/2011 1112/2001
46 d 1122/2012 0122/1012
351 d 1122/2012 1112/2002
476 d 1122/2012 1121/2011
162 d 1122/2101 1022/2001
46 d 1122/2201 0122/1201
548 d 1122/2201 1121/2200
36 d 1122/2211 1022/2111
279 d 1122/2211 1112/2201
162 d 1222/2011 0222/1011
594 d 1222/2012 1212/2002
279 d 1222/2112 1122/2012
36 d 1222/2112 1221/2111
594 v 0000
594 v 0001
594 v 0002
348 v 0011
348 v 0012
144 v 0022
-216 v 0111
486 v 0112
486 v 0122
108 v 0222
108 v 1000
108 v 1001
246 v 1002
288 v 1011
-46 v 1012
594 v 1022
-442 v 1111
486 v 1112
594 v 1122
594 v 1222
-594 v 2002
162 v 2011
594 v 2012
594 v 2022
-36 v 2111
594 v 2112
594 v 2122
594 v 2222"""
PRIMAL="""891 76
891 0000
891 0001
891 0002
255 0011/1000
62 0011/1100
462 0011/1200
112 0011/2200
10 0012/1000
255 0012/1001
51 0012/1101
11 0012/1101/2000
56 0012/1200
131 0012/1201
10 0012/1201/2000
255 0012/1201/2100
112 0012/2201
1 0022/1001
12 0022/1011
223 0022/1011/2000
20 0022/1011/2100
21 0022/1111/2001
42 0022/1201/2110
198 0022/1211/2101
112 0022/2211
255 0111/1001
42 0111/1002
22 0112/1000
255 0112/1002
10 0112/1010
31 0112/1011
5 0112/1011/2000
21 0112/1011/2100
198 0112/1011/2200
42 0112/1021/2200
21 0122/1001
10 0122/1002
15 0122/1012/2101
240 0122/1012/2201
1 0122/1101
21 0122/1111/2002
213 0122/1111/2100
10 0122/1211/2001
1 0122/1211/2101
20 0122/1211/2200
10 0122/2100
5 0122/2101
1 0222/1012/2201
22 0222/1112/2000
223 0222/1112/2002
5 0222/1112/2011
20 0222/2012
155 1012/2201
112 1022
1 1022/2001
255 1022/2011
42 1022/2111
42 1022/2201
396 1022/2211
12 1112/2002
51 1112/2011
42 1112/2021
48 1122
16 1122/2001
1 1122/2002
255 1122/2012
1 1122/2101
255 1122/2111
42 1122/2211
120 1222
1 1222/2012
255 1222/2112
23 2012
891 2022
86 2112
891 2122
891 2222"""

def expand(s,dual):
    top,*body=s.splitlines()
    k,n=map(int,top.split())
    need(k>0 and n==len(body),'certificate header')
    W={}
    for line in body:
        f,*t=line.split();f=int(f)
        if dual:
            if t[0]=='v':
                _,x=t
                a=('v',vec(x))
            else:
                d,u,v=t
                need(d=='d'and f>0,'descent sign')
                a=('d',unpack(u),unpack(v))
        else:
            need(len(t)==1 and f>0,'clique weight')
            a=unpack(t[0])
        for j in orbit(a):
            need(j not in W,'duplicate')
            W[j]=f
    return k,W

def verify(dual=FLOOR,primal=PRIMAL):
    G,W=build()
    z,d=expand(dual,True)
    b,f=expand(primal,False)
    need(set(d)<=set(W)and set(f)<=set(G),'support')
    D=Counter();C=Counter()
    for j,v in d.items():
        if j[0]=='v':C[j[1]]+=v
        else:D[j[2]]+=v;D[j[1]]-=v
    coef=Counter(sum(C[x]for x in g)+sum(D[e]for e in combinations(g,2))for g in G)
    need(max(coef)<=z,'per-code coefficient')
    c=Counter();a=Counter()
    for j,v in f.items():
        for p in j:c[p]+=v
        for e in combinations(j,2):a[e]+=v
    need(all(c[x]==b for x in V)and all(a[j[1]]<=a[j[2]]for j in W if j[0]=='d'),'fractional cover')
    r=Fraction(sum(C.values()),z)
    need(r==Fraction(sum(f.values()),b)==Fraction(12817,297)>43,'strong duality')
    # Spectral separation: before rounding, the ratio exceeds 2 every 193 blocks.
    gain=r/43
    k=1
    while gain**k<2:k+=1
    need(k==193,'first bit')
    bounds=[1,45]
    first=[]
    for j in range(2,201):
        bounds.append(ceil(r*bounds[-1]))
        if (bounds[-1]-1).bit_length()>(43**j-1).bit_length():
            first.append(j)
    return dict(numerator=r.numerator,denominator=r.denominator,scale=z,rhs=sum(C.values()),
                primal_scale=b,primal=sum(f.values()),dual_terms=len(d),tight=coef[z],
                cliques=len(G),bit_step=k,first_strict_bits=first[:6],recursion=bounds[:10])

if __name__=='__main__':print(verify())
