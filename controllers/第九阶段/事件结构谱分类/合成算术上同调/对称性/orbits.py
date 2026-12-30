"""A 44-fold multiplier for history-sensitive controllers and independent S3.
Prices and fractional covers scaled by 2. No optimisation software.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement,product
from catalog import order
from basis import need
from torsion import P
import json

# d=0,1,2. Columns are sorted proper counts 000,001,...,222.
W=('2221100100','2112102200','0002122222')
COVER="""
0000:2 0001:2 0002:2 0011/1100:2 0012/1201/2100:1 0012/2201:1
0022/1011/2200:2 0022/1211/2200:1 0111/1000:2 0112/1002:2
0122/1012/2201:1 0122/1211/2100:1 0222/1111/2000:2 1022/2011:2
1122/2211:2 1222/2111:2 2022:2 2122:2 2222:2"""
def apply(x,p):return tuple(x[i]for i in p)
def audit(W=W,cover=COVER):
    E,_,T=order.charts()
    V=order.V
    charts={(x,)for x in V}|E|T
    stabilizer={x:{p for p in P if apply(x,p)==x} for x in V}
    rows=list(combinations_with_replacement(range(3),3))
    weights={x:int(W[x[0]][rows.index(tuple(sorted(x[1:])))])for x in V}
    need(sum(weights.values())==88 and min(weights.values())>=0,'wrong value')
    mul={}
    fee=Counter()
    for t in charts:
        k=set.intersection(*(stabilizer[x]for x in t))
        mul[t]={x:Fraction(len(k),len(stabilizer[x]))for x in t}
        charge=sum(weights[x]*mul[t][x]for x in t)
        need(0<=charge<=2,'bad charge')
        fee[str(charge)]+=1
    used=set()
    occ=Counter()
    total=0
    for a in cover.split():
        s,u=a.split(':')
        m=int(u)
        need(m>0,'negative mass')
        for g in {tuple(apply(x,p)for x in order.unpack(s))for p in P}:
            need(g in charts and g not in used,'bad upper support')
            used.add(g)
            total+=m
            for x,v in mul[g].items():occ[x]+=v*m
    need(total==88 and min(occ[x]for x in V)>=2,'opposite direction')
    return dict(classes=len(charts),profile=dict(fee),certificate=sum(weights.values()),
                opposite=total,price=44,columns=[''.join(map(str,x))for x in rows])

def crossing(cycle=False):
    base,free,single,cold=(51,50,54,1) if cycle else (44,43,47,3)
    result={}
    for n in range(1,301):
        i=base**(n-1)*single
        d=3*free**n+cold**n
        u=(i-1).bit_length();v=(d-1).bit_length()
        if i>d and 'separate'not in result:
            result['separate']=dict(copies=n,independent_lower=i,diagonal_upper=d)
        if u>v:
            result['bit']=dict(copies=n,lower_bits=u,upper_bits=v)
            return result
    raise ValueError('no separation')
if __name__=='__main__':print(json.dumps([audit(),crossing(),crossing(True)],indent=2))
