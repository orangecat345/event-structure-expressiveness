"""The ten oriented representatives can be chosen coherently on a linked pair."""
from itertools import product
from collections import defaultdict,Counter
from functools import lru_cache
from reference import demand
from corner import SELECT,OTHER,physical,FORK,route,execute
from profiles import B,CORNERS,bit
# role numbers as in profiles.py. D with orientation 0 has reversed anchors.
NAT=(21,28,29,19,24,25,20,23,33,31)
SEL={e[0]:e for e in SELECT}
ARROWS={8:((2,1,'a'),(4,0,'d'),(5,0,'b')),
        9:((1,0,'a'),(6,1,'d'),(7,1,'c')),
        4:((0,0,'b'),),5:((0,0,'d'),),
        6:((3,0,'c'),),7:((3,0,'d'),)}
def pair(i,k):
    _,u,v,_=SEL[NAT[i]]
    return tuple(physical(t,k)for t in ((v,u)if i==8 else(u,v)))
def apply(i,j,f,w,k):
    src=pair(i,k)
    tag=k;letters=[]
    for t in w:
        p='dabc'.index(t)
        letters.append(2*p+(tag>>p&1))
        tag^=1<<p
    demand(all(execute(src[r],letters)==pair(j,tag)[r^f]for r in range(2)),'incorrect route',i,j,f,k)
    return tag
def lifted(i,k):
    out={i:k}
    for j,f,w in ARROWS[i]:
        q=apply(i,j,f,w,k)
        for h,l in (lifted(j,q).items()if j in ARROWS else [(j,q)]):
            demand(out.setdefault(h,l)==l,'branch does not meet')
    return out
def check():
    parts=defaultdict(list)
    for i in (8,9):
        for k in range(16):
            z=lifted(i,k)
            p=tuple(pair(j,z[j])[0][1]for j in sorted(z)if j<4)
            parts[i,p].append(z)
    demand(len(parts)==8 and all(len(v)==4 for v in parts.values()),'linked components',dict(parts))
    visits=[Counter()for _ in range(10)]
    for i,p in parts:
        if i!=8:continue
        for a,b in product(parts[8,p],parts[9,p]):
            m={**a,**b}
            demand(len(m)==10,'full role data')
            for j,k in m.items():visits[j][k]+=1
    demand(all(v==dict.fromkeys(range(16),4)for v in visits),'not uniform')
    return dict(edges=sum(map(len,ARROWS.values())),linked=len(parts)//2,coherent_samples=sum(visits[0].values()),multiplicity=4)
if __name__=='__main__':print(check())
