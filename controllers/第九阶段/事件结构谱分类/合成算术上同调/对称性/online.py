"""Canonicalise input letters online. Independent of the number of copies.
Demonstrate the wrapper from a deliberately asymmetric implementation.
"""
from collections import Counter,defaultdict
from pathlib import Path
from functools import lru_cache
import json,sys
import torsion as H
from basis import need
from tables import C,flipmask
from itertools import product

def relabel(g,a):
    p,r=g
    if a<3:return 3-p[3-a]
    if a==3:return 3
    i,b=divmod(a-4,2)
    v=(i+1)%4
    return 4+2*((p[v]-1)%4)+(b^(r>>v&1))
A=[[relabel(g,i)for i in range(12)]for g in H.U]
LANES=[i for i,(p,k)in enumerate(H.U)if not k]
ROT=[i for i in LANES if H.sign(H.U[i][0])==1]
ALL=list(range(len(H.U)))
INV=[row.index(0)for row in H.T]
def canonical(group):
    states=[tuple(group)]
    idx={states[0]:0}
    step=[]
    for d in states:
        w=[]
        for a in range(12):
            t=min(A[i][a] for i in d)
            h=tuple(i for i in d if A[i][a]==t)
            need(h and all(i in d for i in h),'no continuation')
            if h not in idx:
                idx[h]=len(states);states.append(h)
            w.append((t,idx[h]))
        step.append(w)
    shift={}
    for z in group:
        shift[z]=[idx[tuple(sorted(H.T[g][INV[z]]for g in v))]for v in states]
        need(shift[z][0]==0,'not fixed initially')
        for i,x in enumerate(step):
            for a,(t,j) in enumerate(x):
                need(step[shift[z][i]][A[z][a]]==(t,shift[z][j]),'not equivariant')
    return states,step,shift
def wrap(group,firstErased):
    base=C.compile_cover(erased=firstErased)
    states,step,shift=canonical(group)
    _,tab,_=C.structure(C.FULL)
    rev=lambda i,out:(flipmask(out[0],H.U[INV[i]][0]),bool(out[1]))
    begin=(0,base['start'])
    todo=[((0,0),begin)]
    R=defaultdict(set)
    R[0,0].add(begin)
    view={};move={};checks=0
    for cut,(i,k)in todo:
        obs=tab[cut][:2]
        v=base['table'][k]
        need(all(rev(g,v['out'])==obs for g in states[i]),'bad decoder')
        need(view.setdefault((i,k),obs)==obs,'ambiguous output')
        for a,y in tab[cut][2].items():
            b,j=step[i][a];l=v['next'][b]
            need(type(l)is int,'bad update')
            need(move.setdefault((i,k,a),(j,l))==(j,l),'ambiguous edge')
            checks+=1
            if (j,l)not in R[y]:
                R[y].add((j,l))
                todo.append((y,(j,l)))
    need(set(R)==set(tab),'missing cuts')
    for z in group:
        for (i,k),(t,f) in view.items():
            need(view[shift[z][i],k]==(flipmask(t,H.U[z][0]),f),'not covariant')
        for (i,k,a),(j,l)in move.items():
            need(move[shift[z][i],k,A[z][a]]==(shift[z][j],l),'graph equivariance')
    w=1+int(not firstErased)
    need(len(view)<=len(states)*len(base['table'])and max(map(len,R.values()))<=len(states)*w,
         'excess overhead')
    return dict(group=len(group),original_erased=firstErased,cosets=len(states),
                sizes=dict(Counter(map(len,states))),codes=len(view),width=max(map(len,R.values())),
                reachable_pairs=len(todo),steps=checks,reset_width=len(R[0,0]))

def bounds(q,cycle=True):
    need(1<=q<=256,'number of copies')
    m,e= (50,52)if cycle else (43,45)
    cold=1 if cycle else 3**q
    diagonal_history=min((m+4)**q,3*m**q+cold)
    free_e=e**q
    c3,s3=(429,54)if cycle else (373,47)
    # One asymmetric active factor contributes c3/8 or s3.
    # On the cycle use all binomial slices, with rate price in the active windows.
    def lower(g):
        a=50
        from math import comb
        z=1
        for j in range(1,q+1):
            if j>1:a=(g*a+7)//8
            z+=comb(q,j)*7**(q-j)*a
        return 7**q-1+z if cycle else a
    lo=lower(373);hi=lower(376)
    need(lo<=hi<=(e+5)**q and lo*8**q>=c3**q and hi>=s3**q,'rate')
    data=[diagonal_history,free_e,lo,hi,(e+5)**q]
    return dict(copies=q,cycle=cycle,common_history_upper=diagonal_history,
        unrestricted_erased_upper=free_e,rotation_erased_lower=lo,
        full_erased_lower=hi,independent_erased_upper=(e+5)**q,
        bits=[(t-1).bit_length()for t in data])

def audit():
    need(all(A[H.T[i][j]][k]==A[i][A[j][k]]for i,j,k in product(ALL,ALL,range(12))),'alphabet')
    demo=[wrap(g,v)for g,v in product((ROT,LANES,ALL),(False,True))]
    p=[bounds(q,c)for c in (False,True)for q in range(1,19)]
    return dict(wrappers=demo,powers=p)
if __name__=='__main__':print(json.dumps(audit(),indent=2))
