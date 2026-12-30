"""All finite additive alphabets at the packing bound for a singleton proper type.
No search is used for the invariant factors. Optional tables check every cut.
"""
from itertools import product
from math import gcd
from pathlib import Path
import argparse,json
from threshold import prices,weights,linear,box,need,carries,subgroup

def data(R):
    h=prices(R)
    need(h['additive_attains'],'no additive code at the packing price')
    i,j,k=sorted(range(3),key=lambda t:R[t])
    return R[j]+1,R[k]+1,R[3],h['packing'],(i,j,k,3)

def present(R,u=0,v=0):
    p,q,d,L,order=data(R)
    need(isinstance(u,int) and isinstance(v,int) and u>=0 and v>=0,'padding')
    a=p+d+u;b=q+d+v
    n=p*b+q*a
    h=gcd(p,q,a,b)
    need(n==L+u*q+v*p and n%(h*h)==0,'Smith order')
    return dict(order=n,cyclic=h==1,factors=[h,n//h],index_order=order,
        relations=[[p,-q],[a,b]],padding=(u,v))

def cyclic(R,u,v):
    row=present(R,u,v)
    need(row['cyclic'],'not cyclic')
    n=row['order']
    (p,qneg),(a,b)=row['relations'];q=-qneg
    i,j,k,t=row['index_order']
    # Columns of the adjugate. One of these linear combinations is primitive:
    # for each prime dividing n only one or zero residues are forbidden.
    l=0
    while True:
        x=(b+l*q)%n;y=(-a+l*p)%n
        if gcd(n,x,y)==1:break
        l+=1
        need(l<n,'no generator')
    need((p*x-q*y)%n==0 and (a*x+b*y)%n==0,'relations')
    w={i:(p*x)%n,j:x,k:y,t:(x+y)%n}
    return dict(modulus=n,weights=[w[e]for e in range(4)])

def classify(R,n):
    """One normalized relation vector for a proposed generated group size."""
    p,q,d,L,_=data(R)
    if n<L or (n-L)%gcd(p,q):return None
    h=gcd(p,q)
    # Compute a coefficient of q in the Bezout identity for p and q.
    from threshold import bezout
    _,_,t=bezout(p,q)
    u=((n-L)//h*t)%(p//h)
    if u*q>n-L:return None
    v=(n-L-q*u)//p
    return present(R,u,v)

def alternatives(R,n):
    p,q,d,L,_=data(R)
    a=classify(R,n)
    if not a:return []
    u,v=a['padding']
    g=gcd(p,q)
    return [present(R,u+t*(p//g),v-t*(q//g)) for t in range(g)
            if v>=t*(q//g)]

def optimum(R):
    p,q,d,L,_=data(R)
    first=present(R)
    add=0 if first['cyclic'] else min(p,q)
    u=int(add and q<=p);v=int(add and q>p)
    best=cyclic(R,u,v)
    need(best['modulus']==L+add,'least cyclic')
    return dict(reachable_states=L,least_group=first,least_cyclic=best,
        state_bits=(L-1).bit_length(),cyclic_bits=(L+add-1).bit_length())

def verify_table(R,u=0,v=0):
    """Realize the finite group as the image of the adjugate modulo n."""
    t=present(R,u,v)
    n=t['order'];i,j,k,_=t['index_order']
    (p,mq),(a,b)=t['relations'];q=-mq
    def code(x):
        h=x[i]*p+x[j]+x[3];l=x[k]+x[3]
        return (b*h-a*l)%n,(q*h+p*l)%n
    X=box(R)
    def partition(f):
        h={}
        for x in X:h.setdefault(f(x),[]).append(x)
        return list(h.values())
    f=partition(code)
    need(f==partition(lambda x:carries(x,R))and len(f)==prices(R)['packing'],'finite group')
    if t['cyclic']:
        z=cyclic(R,u,v)
        need(partition(lambda x:sum(w*j for w,j in zip(z['weights'],x))%n)==f,'cyclic')
    return len(X)

def exhaust_cyclic(R,n):
    """Exhaust all b,c in the cyclic group. A selected proper singleton
    has been fixed. The two remaining weights follow from optimality.
    """
    p,q,d,L,_=data(R)
    works=set();tested=0
    for x,y in product(range(n),repeat=2):
        if (x*p-y*q)%n or gcd(x,y,n)>1:continue
        tested+=1
        S={(x*(p*u+v+j)+y*(w+j))%n for u in range(2) for v in range(p)
             for w in range(q) for j in range(d+1)}
        # The quotient cannot split a carry class, so L different codes suffice.
        if len(S)==L:works.add((x,y))
    if any(t['cyclic']for t in alternatives(R,n)):
        need(works,'cyclic missing')
    else:need(not works,'unexpected alphabet')
    return tested,len(works)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('counts',type=int,nargs=4,metavar='COUNT')
    p.add_argument('--order',type=int,help='classify finite generated alphabet of this cardinality')
    a=p.parse_args()
    o=optimum(a.counts)
    if a.order is not None:o['at_order']=alternatives(a.counts,a.order)
    print(json.dumps(o,indent=2))
