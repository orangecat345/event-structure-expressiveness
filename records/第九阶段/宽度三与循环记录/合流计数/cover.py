"""Independent branch search over local observations on a bounded number of inputs.
Choose one previously unmet pair of cuts; branch on the first cell
which is allowed to separate it. A branch stops once a solution is valid.
"""
from enumerate_cells import valid,reps,universe,eq,expand
from join import need,selected
from itertools import combinations,product
from collections import Counter
def basis(n):
    unit=(0,1)
    xs=[(unit,(i,),1)for i in range(n)]
    gates=[(0,1,1,0),(0,1,1,1),(0,1,2,0)]
    for i,j in combinations(range(n),2):
        xs.extend((p,(i,j),(len(set(p))-1).bit_length())for p in gates)
    return xs
def local():
    need(len(reps(True))==10)
    d=universe(2)
    costs={(1<<6)-1:0}
    for p,w,k in basis(2):
        g=expand(2,d,p,w)
        for r,x in list(costs.items()):
            costs[r&g]=min(costs.get(r&g,100),x+k)
    need(costs=={eq(p,d):w for p,w in reps(True).items()})
    return len(costs)
def setup(n,lamp):
    pairs=universe(n);full=(1<<n)-1
    cells=basis(n)
    masks=[expand(n,pairs,p,ids)for p,ids,k in cells]
    price=[k for p,ids,k in cells]
    demands={}
    for j,(s,t)in enumerate(pairs):
        if (s&t)==s and (t!=full or lamp):
            ok=sum(1<<i for i,q in enumerate(masks)if not(q>>j&1))
            demands[ok]=1<<j
    # Removing supersets is valid because a hit on a smaller set
    # necessarily hits the larger one.
    d=sorted(demands,key=int.bit_count)
    todo=[]
    for a in d:
        if not any(v&a==v for v in todo):todo.append(a)
    return pairs,masks,price,todo,[demands[a]for a in todo]
def search(n,target,lamp=False,bits=False,max_nodes=200_000_000):
    pairs,masks,price,dem,tests=setup(n,lamp)
    h=1<<n
    rows=[((1<<j)-1)<<(j*(j-1)//2)for j in range(1,h)]
    # A lower bound on the number of classes is the current number
    # of distinct signatures. A strict refinement always increases it.
    found=set();vis=attempts=prunes=missing=0
    def go(r,allow,w,todo):
        nonlocal vis,attempts,prunes,missing
        vis+=1
        if vis>max_nodes:raise ValueError('configured work limit')
        if bits:
            if w>target or w==target and todo:prunes+=1;return
        else:
            size=1
            if size>target or size==target and todo:prunes+=1;return
            for v in rows:
                if not r&v:
                    size+=1
                    if size>target or size==target and todo:prunes+=1;return
        if not todo:
            fee=w if bits else size
            need(fee==target,'better than claimed',fee,n)
            found.add(r)
            return
        best=10000;use=0
        for a in selected(todo):
            b=allow&dem[a];q=b.bit_count()
            if not q:missing+=1;return
            if q<best:best=q;use=b
        for i in selected(use):
            allow^=1<<i
            attempts+=1
            go(r&masks[i],allow,w+price[i],todo&~hit[i])
    hit=[sum(1<<j for j,g in enumerate(dem)if g>>i&1)for i in range(len(masks))]
    go((1<<len(pairs))-1,(1<<len(masks))-1,0,(1<<len(dem))-1)
    need(found,'search exhausted')
    return found,dict(cases=len(dem),visits=vis,cut=prunes,blocked=missing,solutions=len(found))
if __name__=='__main__':
    import sys
    n=int(sys.argv[1]);k=int(sys.argv[2])
    print(local())
    print(search(n,k,'--lamp'in sys.argv,'--bits'in sys.argv)[1])
