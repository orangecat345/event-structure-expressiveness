"""Finite ingredients for K_q(2^q-1).  See 任意份的倒数第二档.md.
The argument for unbounded q is by induction, not a numerical extrapolation.
Only Python's standard library and the prior integer certificate are used.
"""
from collections import Counter
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations,product
from math import comb,prod
from pathlib import Path
from reference import ROOT,demand
from corner import FACES,SELECT,TER,PRE,step,out,physical,distinct,route,blocked
from anchors import SKELETON,ORD
from grids import mode

ISOLATED={i for i in ORD if len(FACES[i])==1}
OTHERS=set(range(50))-ISOLATED
SOURCE={r[0]:r for r in SELECT}
PARENT={19:23,21:25,28:31,29:33}
HIGH={28,29,31,33}
DUAL={31,33}

def sector():
    defs=spec_from_file_location('return_87',ROOT/'回程与记忆'/'certificate.py')
    c=module_from_spec(defs)
    defs.loader.exec_module(c)
    old=c.audit()[0]
    c.charts()
    isolated={tuple(map(int,FACES[i][0]))for i in ISOLATED if i<43}
    demand(len(isolated)==14 and len(ISOLATED)==21,'isolated classes')
    sets={i:{physical(t,k)for t in FACES[i]for k in range(16)}for i in range(50)}
    sep=0
    real=set().union(*(sets[i] for i in OTHERS))
    demand(len(real)==236 and all(p[0]==0 for p in real),'sector size')
    demand(set().union(*sets.values())=={(0,i) for i in range(256)}|{(i,0)for i in range(1,8)},'basis')
    for i in ISOLATED:
        for j in set(sets)-{i}:
            for x,y in product(sets[i],sets[j]):
                demand(distinct(x,y),'two sectors overlap',x,y)
                sep+=1
    lines=c.data()
    scale=6*int(lines[0])
    total=0;weights=Counter();excluded=Counter()
    terms=0
    for line in lines[1:]:
        mul,v,col,*parts=line.split()
        x,=c.parse(v)
        i=int(col)
        bad=list(map(c.parse,parts))
        w=int(mul)
        if x in isolated:
            demand(i<0 and not bad,'isolated contribution coupled')
            for p in c.P:excluded[c.perm(x,p)]+=w
            continue
        terms+=1
        demand(i<0 or c.dec(x,i)not in isolated,'redirect to another sector')
        for p in c.P:
            for C in c.terms(x,i,bad):
                d=c.rotate(C,p)
                demand(not (isolated & set(d)),'other sector used')
                weights[d]+=w
            total+=w
    demand(set(excluded)==isolated and set(excluded.values())=={scale},'excluded weights')
    demand(max(weights.values())<=scale and total==29*scale,'restricted multiplier')
    return dict(old_rows=old['rows'],restricted_rows=terms,denominator=scale,
                rhs=total,maximum=max(weights.values()),isolated=len(ISOLATED),
                named_nonisolated=len(real),physical_separations=sep)

def maps():
    sample={i:[]for i in PARENT}
    for t,p in PARENT.items():
        for k in range(16):
            kind,sign,u,v,w=route(SOURCE[p],k)
            j=k^(1<<(0 if t in (19,21)else 1))
            demand([u,v]==[physical(s,j)for s in SKELETON[t]],'bad parent',t,p,k)
            sample[t].append(j)
        demand(sorted(sample[t])==list(range(16)),'no permutation')
    demand(len(set(map(tuple,sample.values())))==2,'parent charts')
    hist=Counter()
    for i in TER|set(PARENT.values()):
        for k in range(16):
            kind,sign,x,y,w=route(SOURCE[i],k)
            hist[x[1],sign,bool(w)]+=1
    demand(len(hist)==8*4 and set(hist.values())=={4},'each endpoint has 4 source names')
    return dict(parents=PARENT,permutations=2,frequencies=len(hist),multiplicity=4)

def action_classes():
    # Regenerate all named states, and the quotient in exactly the order of mode.txt.
    def name(p):
        x,y=p
        return (x,tuple(((y>>(2*i))&3).bit_count()for i in range(4)))
    U=[(x,y)for x in range(8)for y in range(256)if not x&blocked(y)]
    ids={a:i for i,a in enumerate(sorted({name(p)for p in U}))}
    to={p:ids[name(p)]for p in U}
    sets={};moves={}
    for p,s in to.items():
        demand(sets.setdefault(s,out(p))==out(p),'observation')
        T={}
        for a in range(12):
            y=step(p,a)
            if y is None:continue
            h=a//2 if a<8 else a-4
            demand(T.setdefault(h,to[y])==to[y],'identity dependence')
        demand(moves.setdefault(s,T)==T,'action set')
    groups=[]
    for line in mode().splitlines():
        b=list(map(int,line.split()))
        g=dict(zip(b[1::2],b[2::2]))
        demand(len(g)==b[0] and len({sets[s]for s in g})==1,'group output')
        groups.append(g)
    demand(len(ids)==94 and len(groups)==50,'sizes')
    cover={p:{i for i,h in enumerate(groups)if p in h}for p in sets}
    forks={p:sorted(t)for p,t in cover.items()if len(t)!=1}
    demand(forks=={38:[21,28],42:[19,29]},'fork names',forks)
    for i in HIGH:
        demand(sorted(groups[i].values())==[0,1],'direction pair')
        if i not in DUAL:
            demand(next(p for p,b in groups[i].items()if not b)in forks,'centre')
    kinds=Counter()
    for i,h in enumerate(groups):
        for a in range(8):
            z={p:moves[p][a]for p in h if a in moves[p]}
            if not z:continue
            F=set(z.values())
            T={j for j,t in enumerate(groups)if F<=t.keys()}
            demand(T,'uncovered step',i,a,F)
            if T-HIGH:kinds['ordinary']+=1;continue
            j=min(T)
            if len(F)==1:
                u=groups[j][next(iter(F))]
                demand(u or j in DUAL,'terminal 0 without low alternative')
                kinds['bit'+str(u)]+=1
            else:
                demand(i in DUAL and j=={31:28,33:29}[i] and all(h[p]==groups[j][v]for p,v in z.items()),
                       'nontrivial direction change',i,a,j)
                kinds['identity']+=1
    demand(kinds=={'ordinary':152,'identity':2,'bit0':4,'bit1':6},'action types',kinds)
    return dict(named=len(U),folded=len(ids),groups=len(groups),forks=forks,classes=kinds)

def coeff(f):
    # Forward differences express a polynomial as sum a_j * binomial(x,j).
    v=[f(i)for i in range(7)]
    a=[]
    while v:
        a.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return a

def ratio(q,k):
    return 9*prod(q+i for i in range(1,6))*(8*q+20)-100*(k+1)*(k+2)*prod(q-k+i for i in range(1,4))*(8*q+60)

def extra(q):return 2*q*4**(q-1)
def arithmetic():
    # For q>=8: (B(q+1)/B(q))^5 < 50^2.
    demand(9**5<2**5*50**2 and extra(8)**5<50**16,'tail')
    for q in range(2,8):
        demand(extra(q)<50**(2*q//5+1),'small powers')
    # 3q/2 * ((2/5)*4^(2/5))^q <= 3q/2*(7/10)^q < 19/10.
    demand(4**5*4**2<7**5 and 9*7**3<2*19*10**2 and 7*4<10*3,'potential')
    demand(3*2*7**2<2*19*10 and 105*4+380==200*4,'induction coefficients')
    starts=[]
    for q,k in [(2,1),(5,2),(8,3)]:
        a=comb(q,k)*21**k
        b=(8*q+20)*70**(k-1)
        demand(a>b,'first binomial',q,k)
        starts.append([q,k,a,b])
    curves=[]
    for q,k in [(5,2),(8,3)]:
        a=coeff(lambda x:ratio(q+5*x,k+2*x))
        demand(min(a)>0,'ratio coefficients',a)
        curves.append(a)
    for q in range(2,151):
        b=extra(q)
        d=0
        for n in range(1,q):
            k=q-n
            d=3*(b//50**k+35*d)
            demand(d*20**k<=4*10**n and d<=10**n,'missing products',q,n)
            if 50**k<=b:
                demand(5*k<=2*q and (8*q+20)*70**(k-1)<comb(q,k)*21**k,'slack',q,k)
        demand(2**(q-1)+1<=2**q-1,'peak width')
    return dict(initial_binomials=starts,positive_differences=curves,
                finite_regression=[2,150],formula=[(q,2**q-1,extra(q),50**q+extra(q))for q in range(1,11)])
def verify():
    return dict(sectors=sector(),transport=maps(),upper=action_classes(),certificates=arithmetic())
if __name__=='__main__':
    import json
    print(json.dumps(verify(),indent=2))
