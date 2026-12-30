"""Exact packing threshold for three proper supports and one full support.
Coordinates a,b,c,d count pending returns. Construction and tests use integers.
"""
from collections import defaultdict
from itertools import combinations,permutations,product
from math import gcd,prod
from pathlib import Path
import argparse,json,sys
HERE=Path(__file__).resolve().parent
if str(HERE.parent) not in sys.path:sys.path.insert(0,str(HERE.parent))
from basis import need
from returns import box,groups,counted,TRI,star

def cover(x):return sum(bool(a)for a in x)>=2

def prices(R):
    need(len(R)==4 and all(isinstance(i,int)and i>=1 for i in R),'four positive multiplicities')
    a,b,c,d=R
    v=(a+1)*(b+1)*(c+1)
    p=a+b+c+1
    l=v+d*p
    z=sorted(R[:3]);g=gcd(z[1]+1,z[2]+1)
    exact=min(R)==1
    return dict(multiplicities=list(R),proper_box=v,no_cover=p,packing=l,
      history_lower=l+(not exact),packing_attained=exact,
      order_free_rate_lower_twice=2*l+(not exact),
      additive_attains=z[0]==1,required_torsion=g if z[0]==1 else None,
      positive=(d+1)*v-d*(z[0]+1)*z[1]*z[2])

def bezout(p,q):
    u,v=1,0
    w,z=0,1
    while q:
        h=p//q
        p,q=q,p-h*q
        u,w=w,u-h*w
        v,z=z,v-h*z
    return p,u,v

def weights(R):
    """The free coordinate and one coordinate mod g. No mod when g=1."""
    need(prices(R)['additive_attains'],'needs a singleton proper support')
    i,j,k=sorted(range(3),key=lambda t:R[t])
    p=R[j]+1;q=R[k]+1
    g,u,v=bezout(p,q)
    need(g==gcd(p,q)and u*p+v*q==g,'Bezout')
    w={i:(p*q//g,0),j:(q//g,u%g),k:(p//g,(-v)%g),3:((p+q)//g,(u-v)%g)}
    return [w[h]for h in range(4)],g

def linear(x,w,g):
    a,b=(sum(k*l for k,l in zip(x,t))for t in zip(*w))
    return a,b%g

def carries(x,R):
    i,j,k=sorted(range(3),key=lambda t:R[t])
    b,t=divmod(x[j]+x[3],R[j]+1)
    c,u=divmod(x[k]+x[3],R[k]+1)
    return x[i]+b+c,t,u

def machine(R):
    """Closed partition for every tight case. Return counts in order a,b,c,d."""
    R=tuple(R);P=prices(R)
    need(P['packing_attained'],'no realization at the packing bound')
    need(prod(a+1 for a in R)<=2500,'large box: ask for prices only')
    X=box(R)
    if min(R[:3])==1:
        w,g=weights(R)
        sets=groups(lambda x:linear(x,w,g),X)
        need(sets==groups(lambda x:carries(x,R),X),'group vs carries')
    else:
        need(R[3]==1,'one full')
        def target(x):
            if x[3] or not cover(x[:3]):return x
            return tuple((n-1)%(m+1)for n,m in zip(x[:3],R[:3]))+(1,)
        sets=groups(target,X)
    # Re-encode vectors as integer lists. No assumption of single-digit capacity.
    index={x:j for j,t in enumerate(sets)for x in t}
    need(len(index)==len(X),'partition')
    table=[]
    for t in sets:
        nxt=[]
        for i in range(4):
            s={index[x[:i]+(x[i]-1,)+x[i+1:]]for x in t if x[i]}
            need(len(s)<=1,'congruence')
            nxt.append(next(iter(s),None))
        out={7 if x[3] or cover(x[:3]) else sum(m for m,k in zip(TRI,x) if k) for x in t}
        need(len(out)==1,'decoder')
        table.append(dict(members=t,blocked=out.pop(),next=nxt))
    need(len(sets)==P['packing'],'bound missed')
    if max(R)<10:
        z=counted(TRI,R,sets)
        need(not z['repeated']and all(a['next']==b['next']and a['blocked']==b['blocked']
             for a,b in zip(table,z['table'])),'second table check')
    return dict(start=index[R],states=len(sets),table=table)

def subgroup(R):
    w,g=weights(R)
    i,j,k=sorted(range(3),key=lambda t:R[t])
    p=R[j]+1;q=R[k]+1
    def mul(n,x):
        a,b=w[x];return n*a,(n*b)%g
    need(mul(p,j)==mul(q,k)==mul(1,i),'common multiple')
    u,v=mul(p//g,j),mul(q//g,k)
    need(u[0]==v[0]and (u[1]-v[1])%g==1%g,'primitive torsion')
    for t in range(1,g):
        s=mul(t*p//g,j);r=mul(t*q//g,k)
        need(s[0]==r[0]and s[1]!=r[1]and 0<t*p//g<p and 0<t*q//g<q,'lost torsion')
    return dict(modulus=g,weights=w,proper_order=[i,j,k])

def solve(R,details=False):
    z=prices(R)
    if z['additive_attains']:z['group']=subgroup(R) if min(R)<=1 and max(R)<=1000 else dict(
        modulus=weights(R)[1],weights=weights(R)[0])
    if z['packing_attained']:z.update(history=z['packing'],erased=z['packing'])
    if all(i==2 for i in R):
        z.update(history=43,erased=45,order_free_rate_lower_twice=87,
                 reference='../顺序代价.md')
    if details:z['machine']=machine(R)
    return z

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('counts',nargs=4,type=int,metavar='COUNT',help='positive counts of a,b,c,d')
    p.add_argument('--detail',action='store_true',help='construct the tight partition (small boxes only)')
    a=p.parse_args()
    if a.detail and min(a.counts)>1:p.error('packing impossible here; omit --detail')
    print(json.dumps(solve(a.counts,a.detail),ensure_ascii=False,indent=2))
if __name__=='__main__':main()
