"""Ordered products. An exact fractional price for the constraints involving
one simultaneous deletion, including reassembly of whole projected cliques.
"""
from itertools import combinations,permutations
from collections import Counter,defaultdict
from fractions import Fraction
from order import V,charts,unpack,vec
from basis import need
from returns import down
from multiplier import cp,perm,P

CERT="""8
8 0000
8 0001
8 0002
2 0011
2 0012
2 0022
2 0111
2 0112
2 0122
6 1000
6 1001
6 1002
5 1011
-2 1012
8 1022
6 1111
6 1112
8 1122
8 1222
1 2011
8 2012
8 2022
-2 2111
8 2112
8 2122
8 2222
2 0 1012/2201
1 0 1022/2011
2 0 1022/2201
1 0 1112/2011
2 0 1112/2021
1 0 1122/2011
2 0 1122/2012
2 0 1122/2201
1 0 1222/2011
1 0 1222/2012
2 1 0112/2201
2 1 0122/1211
2 1 0122/2101
4 1 0122/2201
2 1 0122/2211
3 1 0201/2120
1 1 0202/1111
6 1 0202/1121
1 1 0202/2100
6 1 0202/2110
2 1 0202/2120
1 1 0202/2121
2 1 0212/2201
6 1 1112/2100
6 1 1112/2101
4 1 1112/2201
4 1 1122/2201
8 1 1122/2211
5 1 1202/2110
3 1 1202/2111
6 1 1202/2120
4 1 1202/2121
1 1 1212/2102
1 1 1212/2110
3 1 1212/2111
2 1 1212/2120
7 1 1212/2200
5 1 1212/2201
7 1 1222/2102
8 1 1222/2211
2 1 0122/1201/2110
2 1 0122/1211/2100
2 1 0122/1211/2101
2 1 0122/1211/2200
1 1 0202/1111/2100
6 1 0202/1121/2100
6 1 0202/1121/2110
6 1 0212/1121/2100
6 1 0212/1121/2110
6 1 0222/1112/2100
6 1 0222/1112/2101
4 1 0222/1112/2201
1 1 0222/1201/2120
PRIMAL 18
18 0000
18 0001
18 0002
6 0011/1000
9 0011/1200
3 0011/2200
6 0012/1001
1 0012/1200
4 0012/1201
4 0012/1201/2100
3 0012/2201
4 0022/1011
2 0022/1011/2000
1 0022/1200
4 0022/1211/2101
3 0022/2211
6 0111/1001
6 0112/1002
2 0112/1011/2000
4 0112/1011/2200
2 0122/1012/2001
4 0122/1012/2201
2 0122/1111/2001
2 0122/1111/2100
2 0222/1112/2002
2 0222/1112/2011
4 1012/2201
3 1022
6 1022/2011
1 1022/2200
8 1022/2211
4 1112/2002
6 1122/2012
6 1122/2111
6 1222/2112
1 2012
18 2022
1 2112
18 2122
18 2222"""

def data(certificate):
    lower,upper=certificate.split('PRIMAL ')
    base,*lb=lower.strip().splitlines();scale,*ub=upper.strip().splitlines()
    coef={};pot={};mass={}
    def store(d,k,v):
        need(k not in d,'repeated orbit')
        d[k]=v
    for line in lb:
        w,*z=line.split()
        if len(z)==1:
            for a in {perm(p,vec(z[0]))for p in P}:store(coef,a,int(w))
        else:
            i,t=z
            for u in {(((0,)+p).index(int(i)),cp(p,unpack(t)))for p in P}:store(pot,u,int(w))
    for line in ub:
        w,u=line.split()
        for a in {cp(p,unpack(u))for p in P}:store(mass,a,int(w))
    return int(base),int(scale),Counter(coef),Counter(pot),Counter(mass)

def projections(i,C):
    before=tuple(x for x in C if x[i])
    after=tuple(x[:i]+(x[i]+1,)+x[i+1:] for x in C if x[i]<2)
    return before,after

def check(certificate=CERT):
    z,b,w,phi,mu=data(certificate)
    edge,_,tri=charts()
    U={(x,)for x in V}|edge|tri
    need(min(z,b)>0 and set(w)<=set(V)and set(mu)<=U and all(k>0 for k in mu.values()),'support')
    allowed={(i,C)for C in U if len(C)>1 for i in range(4)if all(x[i]for x in C)}
    need(set(phi)<=allowed and min(phi.values())>=0,'potential support')
    # Each collision combines at most three nonempty pieces. Two of size >= 2 never fit.
    for i,C in allowed:
        need(all(phi[i,C]>=phi[i,p] for p in combinations(C,2)),'not superadditive')
    coeff=Counter()
    occur=Counter();source=Counter();target=Counter()
    for C in U:
        v=0
        for x in C:
            occur[x]+=mu[C]
            v+=w[x]
        for i in range(4):
            A,B=projections(i,C)
            v+=phi[i,B]-phi[i,A]
            if len(A)>=2:source[i,A]+=mu[C]
            if len(B)>=2:target[i,B]+=mu[C]
        coeff[v]+=1
    need(max(coeff)<=z,'class coefficient')
    need(all(occur[x]==b for x in V),'primal cover')
    # Even the extra variables sending a pair into a triple can be set to zero.
    need(all(target[t]>=source[t] for t in allowed),'primal shift')
    rate=Fraction(sum(w.values()),z)
    need(rate==Fraction(sum(mu.values()),b)==Fraction(87,2),'price')
    need(87**59<2*86**59 and 87**60>2*86**60,'rate gap')
    return dict(dual_scale=z,dual_value=sum(w.values()),primal_scale=b,primal_value=sum(mu.values()),
                entries=len(phi),tested=len(allowed),classes=len(U),top=coeff[z],
                smallest=min(coeff),maximum=max(coeff),rate=str(rate),doubling=60)

def powers_report(limit=30):
    """Integer bounds only. U is arbitrary history, E is order erased."""
    need(1<=limit<=256,'display range')
    out=[]
    a=e=1
    def pair(x,y):
        need(x<=y,'interval')
        return dict(states=[x,y],bits=[(x-1).bit_length(),(y-1).bit_length()])
    for n in range(1,limit+1):
        # The second (30) term is charged using the packing only.
        a=(97*a+30*41**(n-1)+2)//3
        e=45 if n==1 else (87*e+1)//2
        h=pair(a,43**n)
        g=pair(e,45**n)
        out.append(dict(n=n,history=h,erased=g,guaranteed_bit_gain=g['bits'][0]-h['bits'][1]))
    if limit>=7:
        v=out[6]
        need(v['history']['bits']==[38,38]and v['erased']['bits']==[39,39],'seven copies')
    return out

if __name__=='__main__':
    print(check())
    for row in powers_report(8):print(row)
