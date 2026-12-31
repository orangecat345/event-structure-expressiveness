"""Exact conditional observations on a finite set of labelled traces.
A test asks x >= t. The context (e.g. corner) is free.
All reported thresholds use the same unit as x.
"""
from collections import defaultdict
from fractions import Fraction
from bisect import bisect_right

def need(test,*why):
    if not test:raise AssertionError(why)

def gaps(points):
    """Return a gap for every adjacent change of answer within one context."""
    tables=defaultdict(dict)
    for key,x,y in points:
        prev=tables[key].setdefault(x,y)
        if prev!=y:raise ValueError(('same observations, different answers',key,x,prev,y))
    demands=[]
    for key,row in tables.items():
        a=sorted(row)
        for l,r in zip(a,a[1:]):
            if row[l]!=row[r]:demands.append((l,r,key,row[l],row[r]))
    return tables,sorted(demands,key=lambda r:(r[1],r[0]))

def choose(demands,twice_error=0):
    """Work in doubled units. One threshold must meet each (2l+e,2r-e].
    The chosen disjoint obstacles are a lower certificate of the same size.
    """
    cover=[];witness=[]
    for l,r,k,a,b in sorted(demands,key=lambda g:(g[1],g[0])):
        left,right=2*l+twice_error,2*r-twice_error
        if left>=right:raise ValueError(('overlapping error intervals',l,r,k,a,b,twice_error))
        if not cover or cover[-1]<=left:
            cover.append(right)
            witness.append((l,r,k,a,b))
    need(all(any(2*l+twice_error<t<=2*r-twice_error for t in cover)for l,r,*_ in demands))
    need(all(2*x[1]-twice_error<=2*y[0]+twice_error for x,y in zip(witness,witness[1:])))
    return [Fraction(t,2)for t in cover],witness

def train(points,kind='right'):
    """Use the shared set of optimal thresholds, then read the local answer."""
    tables,demands=gaps(points)
    bank,witness=choose(demands)
    if kind=='middle':
        # Center each threshold in the intersection for the gaps it hits.
        # Recheck sufficiency because witnesses in different contexts may overlap.
        cover=[]
        for t in bank:
            box=[(x,y)for x,y,*_ in demands if x<t<=y]
            mid=Fraction(max(x for x,y in box)+min(y for x,y in box),2)
            cover.append(mid)
        bank=sorted(cover)
    need(all(any(l<t<=r for t in bank)for l,r,*_ in demands))
    active={};values={}
    for k,row in tables.items():
        first,previous=None,None
        active[k]=[];values[k]=[]
        for x,y in sorted(row.items()):
            if not values[k]:values[k].append(y)
            elif y!=previous:
                active[k].append(next(t for t in bank if first<t<=x))
                values[k].append(y)
            first,previous=x,y
    def guess(k,x):
        return values[k][bisect_right(active[k],x)]
    for k,row in tables.items():
        for x,y in row.items():need(guess(k,x)==y)
    return bank,witness,active,values,guess

def test():
    # An interval contained in a second one, a shared threshold, and a tie.
    rows=[('cold',0,1),('cold',5,2),('cold',9,3),('hot',2,1),('hot',5,2)]
    tables,demands=gaps(rows)
    bank,duals,active,values,guess=train(rows)
    need(bank==[5,9] and len(duals)==2)
    need(guess('cold',5)==2 and guess('hot',4)==1)
    need(choose(demands,2)[0]==[4,8])
    try:choose(demands,3)
    except ValueError:pass
    else:raise AssertionError('open margin')
    try:train(rows+[('hot',5,3)])
    except ValueError:pass
    else:raise AssertionError('conflict')
    # Greedy proof vs. all sets of candidate cuts in a small universe.
    intervals=[(l,r,'k',0,1)for l in range(4)for r in range(l+1,5)]
    trials=0
    for m in range(1<<len(intervals)):
        group=[g for j,g in enumerate(intervals)if m>>j&1]
        possible=[k.bit_count()for k in range(16)if all(any(k>>(t-1)&1 for t in range(l+1,r+1))for l,r,*_ in group)]
        opt=min(possible)
        result,w=choose(group)
        need(opt==len(result)==len(w))
        trials+=1
    return trials
if __name__=='__main__':
    print(test())
