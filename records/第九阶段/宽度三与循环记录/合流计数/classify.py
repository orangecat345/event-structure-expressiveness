"""Compare predicted classes to the *entire* set of optimum partitions."""
from cover import search,basis,local
from enumerate_cells import eq,universe,expand,histogram,valid,reps
from join import need,cost,labels,design,bank,simulate,selected
from itertools import combinations,product
from math import comb
from hashlib import sha256
import json
def pairings(ids):
    if not ids:
        yield []
        return
    for j in ids[1:]:
        for p in pairings([k for k in ids[1:]if k!=j]):
            yield [bank([ids[0],j],'sum')]+p
def closed(n):
    ids=list(range(n))
    if n%2==0:yield from pairings(ids);return
    for i in ids:
        for p in pairings([k for k in ids if k!=i]):yield [bank([i],'sum')]+p
    for t in combinations(ids,3):
        for a,b in combinations(t,2):
            c=next(k for k in t if k!=a and k!=b)
            for p in pairings([k for k in ids if k not in t]):
                yield [bank([a,b],'sum'),bank([b,c],'xor')]+p
def count(n):
    def p(k):return 1 if k<2 else (k-1)*p(k-2)
    return p(n)if n%2==0 else n*p(n-1)+3*comb(n,3)*p(n-3)
def relation(n,cells):
    return eq(labels(n,cells),universe(n))
def models(n):
    z={relation(n,cells)for cells in closed(n)}
    need(len(z)==count(n),n,len(z),count(n))
    path={relation(n,design(n,'path'))}
    if n==2:path.add(relation(n,design(2,'or2')))
    return z,path
def witness(n,cells):
    """Recover the abstract map from an unlabelled set of bank outputs."""
    v=labels(n,cells)
    return sorted(sorted(s for s,y in enumerate(v)if y==x)for x in set(v))
def check(n):
    hold,path=models(n)
    result={}
    for bits,lamp in [(False,False),(False,True),(True,False)]:
        k=cost(n)['cell_bits'if bits else'persistent'if lamp else'pairs']
        actual,summary=search(n,k,lamp,bits)
        expect=path if bits or n<6 and not lamp else hold
        need(actual==expect,n,k,len(actual),len(expect))
        # Stable digest of the entire set of relations, independent of labelling.
        payload=''.join(format(r,'x')+'\n'for r in sorted(actual))
        result['bits'if bits else'lamp'if lamp else'fresh']=dict(
            target=k,**summary,sha256=sha256(payload.encode()).hexdigest())
    return result
def full(n):
    a=histogram(n);d=cost(n)
    need(a['fresh']['min_states']==d['pairs']and a['fresh']['min_bits']==n-1)
    need(a['persistent']['min_states']==d['persistent']and a['persistent']['min_bits']==n)
    return a
def boundary():
    # All possible one- and two-writer tables, up to renaming.
    need(local()==10)
    sample={}
    for w in reps(True):
        x,i,j,b=w
        if i==x:need(b==j);tag='inactive'
        elif j==x:need(b==i);tag='inactive'
        elif i!=b and j!=b:tag='recover'
        elif i==j==b:tag='or'
        else:
            v=(0,1,0,1)if b==i else(0,0,1,1)
            need(all(a!=z or m==n for a,m in zip(w,v)for z,n in zip(w,v)))
            tag='one'
        sample[''.join(map(str,w))]=tag
    for b in range(1,60):
        for m in range(1,60):
            h=cost(m)['persistent'];g=2*h-2**(m//2)
            u=2**m+(2**(b-1)-1)*g
            need(u>=cost(b+m)['pairs'])
            if b+m>=3:need(u+m-1>cost(b+m)['pairs'])
    return sample
if __name__=='__main__':
    import sys
    print(boundary())
    for n in range(1,1+int(sys.argv[1])):
        data=check(n);print(n,[v['solutions']for v in data.values()],flush=True)
