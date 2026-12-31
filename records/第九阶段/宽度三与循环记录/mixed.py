"""Registration masks and excess charges of registered observations.
Each h_i represents two new distinguished points per selected channel.
"""
from math import prod
from itertools import combinations_with_replacement,permutations,product
from collections import Counter
from functools import lru_cache
from reference import HERE,demand
def base(h):
    return prod(50+x for x in h)
def paircap(h,c):
    a,b,k=sorted(h)
    return (52+k)*((50+a)*(50+b)+c)-base(h)
def balanced(h):
    return 6079+39*sum(h)
def target(h):
    return min(balanced(h),paircap(h,16))
H=tuple(combinations_with_replacement((0,2,4,6),3))
def margin(f,delta=0,interior=0,allmasks=True):
    # f gives the three fees in arbitrary order. Delta is charged in
    # addition at the lowest available multiplicity. All units are codes.
    a,b,c=sorted(f,reverse=True)
    return min(((40+i)*(a+delta)+(40+j)*b+(40+k)*c+interior-target((i,j,k)),(i,j,k))
            for i,j,k in (H if allmasks else [(0,0,0)]))
def bound(f,delta,pr):
    return margin(f,delta,max(pr,(10*(sum(f)+delta)+2)//3))
def threshold():
    # Never round before averaging over actual endpoint choices.
    p={h:(3*(target(h)-16*(h[1]+h[2]-2*h[0]))+130+3*h[0]-1)//(130+3*h[0]) for h in H}
    return max(p.values())
def axisprice(t):
    from strength import axes,adjusted
    return [adjusted(a,b)[0]for a,b in axes(*t)]
def indexed(path=HERE/'scratch'/'r146.txt'):
    from check_surface import projected,axes,catalogue
    for i,(t,size,d)in enumerate(catalogue(path)):
        f=axisprice(t)
        demand(sum(f)==d[1] and min(f)>=16,'fee')
        pr=projected(tuple(axes(*t)))
        yield i,t,f,pr
def check():
    from collections import defaultdict
    import json
    proof={tuple(map(tuple,o['t'])):len(o['cert'])for o in json.loads((HERE/'evidence'/'obstructions.json').read_bytes())}
    notes=[]
    for i,t,f,pr in indexed():
        k=proof.get(t,0)
        m,h=bound(f,k,pr)
        if m<=0:notes.append((m,i,h,f,k,pr))
    print(threshold(),len(notes),sum(r[4]>0 for r in notes))
    print(*sorted(notes)[:20],sep='\n')
    return notes
if __name__=='__main__':check()
