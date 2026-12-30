"""Deterministic differential checks. No floating solver or external library."""
from collections import Counter
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from math import prod,comb
import hashlib,json

from context import (X,Y,A,B,C,Z,Z2,need,price,cost,tables,groups,compare,build,score,
                     demo,frontier)
import separate,menu,recover,rational,probes,overhead

def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def brute(u,w):
    return min(prod(p+1 if pick else k+p+1 for pick,(k,p)in zip(ch,u))
               for ch in product((0,1),repeat=len(u))
               if prod(p for pick,(k,p)in zip(ch,u)if pick)<=w)

def joint():
    family=(A,B,C,Z,(3,4))
    checks=0;terms=0
    for length in range(6):
        for u in combinations_with_replacement(family,length):
            curve=frontier(u)
            widths={t['width']for t in curve}|{max(1,t['width']-1)for t in curve}
            for w in sorted(widths):
                need(brute(u,w)==cost(u,w)==min(t['codes']for t in curve if t['width']<=w),
                     'joint subset enumeration')
                checks+=1;terms+=2**length
    return dict(comparisons=checks,subsets=terms)

def tasks():
    # Deliberate empty products, duplicate branches, proportional curves, two orders.
    return [[()],[(A,)],[(B,)],[(),(C,)],[(A,),(C,)],[(B,),(C,),(C,)],
            [(B,C)],[(B,A),(A,)],X,Y,[(Z,)],[(Z,),(B,)],[(Z,),(C,),()],
            [(A,Z)],[(B,Z),(A,)],[(Z2,),(B,Z)],[(A,),(B,Z),(Z2,)],
            [(C,),(C,C),(B,C)],[(),(Z,),(B,),(C,)]]

def dual():
    count=tree=huge=tests=0;fractions=[]
    family=tasks()
    menus=[list(menu.menu(x))for x in family]
    for i,x in enumerate(family):
        for j,y in enumerate(family):
            result=compare(x,y)
            a=menu.ratio(x,y);b=menu.ratio(y,x)
            need(a==Q(result['D'])and b==Q(result['reverse_D']),'primal and dual mismatch')
            need(a*b>=1,'two-sided cost')
            count+=1;tree+=result['trees']
            fractions.append([str(a),str(b)])
            v=[Q(t['left'],price(y,t['extra'],t['width']))for t in menus[i]]
            tests+=len(v)
            need((max(v)<=1)==(a<=1),'blind threshold mismatch')
            if sum(min(r)*w for r,w in tables(y)[1].items())<price(x,(),1):
                need(max(v)==a,'conditional exact menu')
            for u in ((),(B,),(A,Z),(C,Z2),(A,Z,Z2)):
                widths={1,2,3,4,6,9,12,18,36,72}
                for w in widths:
                    d=Q(price(x,u,w),price(y,u,w))
                    need(d<=a and 1/d<=b,'actual product outside bounds')
                    huge+=1
    return dict(pairs=count,trees=tree,blind=tests,direct=huge,sha256=digest(fractions))

def recovery():
    pool=tuple(tasks())+tuple([u]for r in range(4)
        for u in combinations_with_replacement([A,B,C,Z,(7,4)],r))
    samples=0;profiles=0;maxq=0;out=[]
    for x in pool:
        d=recover.audit(x)
        out.append(d);samples+=d['queries']['total'];maxq=max(maxq,d['queries']['total'])
        profiles+=len(d['profiles'])
    return dict(tasks=len(pool),classes=profiles,queries=samples,max_queries=maxq,sha256=digest(out))

def oldPair():
    cases=[]
    for d in range(1,25):
        def make(P):return [tuple(((p+1)*(p**d-1),p)for p in P)]
        x=make([3,3,14]);y=make([2,7,9])
        def slope(k,p):
            need(k+p+1==(p+1)*p**d,'slope')
            return d
        f=recover.spectral_measure(x,slope)
        need(f==recover.spectral_measure(y,slope)and f==Counter({frozenset({(d,126)}):240}),
             'atomic signature')
        a,b=price(x,(),2),price(y,(),2)
        need(a==b*2**d==240*126**d and separate.bits(a)-separate.bits(b)==d,'fixed budget')
        cases.append([a,b])
    # Two orders 2 and 4 vs one order 8; tag multiplicities account for M.
    x=[((3,2),(15,4))]*3;y=[((63,8),)]*5
    need(recover.common_base_measure(x,6)==recover.common_base_measure(y,6),'common-base slopes')
    need(menu.ratio(y,x)>1 and menu.ratio(x,y)==1,'different resources with identical spectrum')
    return dict(n=len(cases),sha256=digest(cases),two_order_ratio=str(menu.ratio(y,x)))

def exchange():
    values=[];terms=0
    for na,nb,nc,p in [(12,5,6,2),(12,6,6,2),(48,12,12,2),
                        (13,7,9,3),(17,7,8,4),(18,9,12,3),(7,5,6,2)]:
        m=p+1
        a,b,c=[(k-m,p)for k in [na,nb,nc]]
        L=[(a,)]*nb+[(b,c)]
        R=[(c,)]*nb+[(b,a)]
        for n in range(1,14):
            v=separate.powers(n,na,nb,nc,p)
            q=separate.ratio(n,Q(na,nc),Q(nb,m))
            need(q==Q(v['ratio']),'single factor formula')
            fees=[0,0]
            for j in range(n+1):
                for i,(z,g)in enumerate(((a,c),(c,a))):
                    u=[z]*j+[b,g]*(n-j)+[v['extra']]
                    fees[i]+=comb(n,j)*nb**j*cost(u,v['budget'])
                    terms+=1
            need(fees==v['codes'],'real optimum prices')
            if n==1:need(q==menu.ratio(L,R)and menu.ratio(R,L)==1,'dual exchange')
            if na*m==nc*nb:
                alpha=Q(na,nc)
                need(q==(1+alpha)**n/sum(comb(n,j)*alpha**min(j,n-j)for j in range(n+1)),
                     'symmetric formula')
            values.append(v)
    return dict(pairs=len(values),terms=terms,sha256=digest(values))

def powers(upper):
    """All self budget plateaux for the A,B,C example by integer convolution."""
    checks=0;trials=0;best=0;rows=[]
    for n in range(1,upper+1):
        l=[0]*(2*n+1);r=l.copy()
        for j in range(n+1):
            for curve,z,g in [(l,A,C),(r,C,A)]:
                # N potential A or C reductions, N-j B reductions.
                terms=sorted([z]*j+[g,B]*(n-j),reverse=True)
                value=comb(n,j)*5**j*prod(k+p+1 for k,p in terms)
                for h in range(2*n+1):
                    curve[h]+=value
                    if h<len(terms):
                        k,p=terms[h];value=value//(k+p+1)*(p+1)
                    trials+=1
        need(l==r and l[0]==90**n and l[-1]==24**n,'single-task powers')
        rows.append(l);checks+=len(l)
        best=max(best,l[0])
    return dict(max_n=upper,entries=checks,terms=trials,sha256=digest(rows))

def tests_menu():
    out=[probes.exact_size(n,n<=22)for n in [*range(1,23),31,32,53,63,64,80,127,128,512,1024]]
    programs=[]
    for p,ratios in [(2,[1,Q(5,3),2,4]),(3,[1,Q(3,2),Q(7,4)]),(4,[1,Q(7,5),Q(9,5)])]:
        for n in (1,2,3,5,7,8,12,16,32):
            programs.append(probes.check(p,ratios,[2**(n//(i+1))for i in range(len(ratios))],n))
    return dict(exact=len(out),menus=len(programs),sha256=digest([programs,out]))

def crosspowers():
    # Compare the two-row product formula with independent exhaustive ties.
    prices=[]
    for n in (1,2,3):
        # Fold n choices algebraically rather than enumerating all words.
        left=[];right=[]
        for j in range(n+1):
            z=5**j*comb(n,j)
            left.extend([(A,)*j+(B,C)*(n-j)]*z)
            right.extend([(C,)*j+(B,A)*(n-j)]*z)
        high=menu.ratio(left,right);low=menu.ratio(right,left)
        need(high==Q(separate.powers(n)['ratio']) and low==1,'n-copy universal exchange')
        prices.append(str(high))
    return prices

def quadratic():
    # Independent comparison using integer lifts, with compressed tags.
    tasks=[]
    for d in (1,2,3,4):
        for n in range(1,8):
            v=overhead.half_checks(d,n)
            tasks.append(v)
    return dict(samples=len(tasks),sha256=digest(tasks),
                quadratic=[str(overhead.exact(1,n))for n in (1,5,32,100,256,512)])

def checkgamma():
    cases=sorted({Q(j,i)for i in range(1,13)for j in range(2*i+1)}|
                 {Q(1,100),Q(7,6),Q(11,4),Q(1,25),Q(6),Q(0)})
    result=[rational.construct(g)for g in cases]
    for q,v in zip(cases,result):
        r=(2*q).numerator//(2*q).denominator
        expect=r if 2*q==r else r+2
        need(v['minimum_kinds']==expect,'generator count')
    return dict(samples=len(result),sha256=digest(result),
                examples=[rational.construct(t)for t in ('1/100','1/4','1/2','2/3','7/6')])

def all_tests():
    return dict(subsets=joint(),compare=dual(),exchange=exchange(),recovery=recovery(),
              separate=oldPair(),special=tests_menu(),boundary=[overhead.boundary_checks(h)for h in range(3,13)],
              powers=powers(52),universal=crosspowers(),symmetric=quadratic(),rational=checkgamma(),
              examples=[separate.summary(n)for n in (1,2,4,8,16,32,64,128,256,512)])
