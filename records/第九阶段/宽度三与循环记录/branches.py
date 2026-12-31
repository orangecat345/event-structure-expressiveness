"""Separate tight lower bounds for every observation mask in the
ten-role and five-role cases. Integer witness checks only.
"""
from itertools import product
from collections import Counter
import json
import thin
from observed import HERE, demand, indexed, NORMAL, check_cert, unit_cost, normal
C=tuple(product((0,6),repeat=3))
def fee(f,p,g,short):
    a,b,c=f
    return min((40*(a+b)+(46 if short else 40)*c+z*a+y*b+x*c+(40+min(x,y,z))*p+g
                -(3425+13*(y+z)+39*x if short else 6079+39*(x+y+z)),(x,y,z))for x,y,z in C)
def weighted(t,evidence):
    # Each conflict forces a positive debt somewhere among its tags.
    # Multiply by the listed weights, add, and test the capacity of EACH tag.
    rows=evidence['witnesses']
    for w in rows:check_cert(t,'joint',[w])
    witnesses=evidence['by_corner']
    demand(len(witnesses)==8,'missing vertex')
    summary=[]
    for h,cuts in zip(C,witnesses):
        usage=Counter()
        total=0
        for j,w in cuts:
            demand(type(w)==int and w>0 and 0<=j<len(rows),'bad weight')
            for u in rows[j][0]:usage[u]+=w
            total+=w
        demand(all(v<=40+h[k//100]for k,v in usage.items()),'overloaded conflict',h)
        demand(total>=1560+13*sum(h),'underpriced',h,total)
        demand(30*(120+sum(h))+total+948>6079+39*sum(h),'bad total')
        summary.append(total)
    return dict(obstructions=len(rows),charges=summary)
def five_roles():
    seen={}
    raw=0
    for r in thin.enumerate_one():
        raw+=1
        k=thin.feature(*r)
        e=46*k[-1]+40*(k[0]+2*k[1]+k[3]+k[4])
        if e>3623:continue
        t=thin.canonical(thin.convert(r))
        if t not in seen:seen[t]=thin.grid_for(t)
        f,g=seen[t]
        demand(e==40*(f[0]+f[1])+46*f[2] and min(f[:2])>=8 and f[2]>=16,'short symmetry')
    demand(raw==189440 and len(seen)==606,'incomplete one layer')
    for i,(t,(f,g)) in enumerate(sorted(seen.items())):yield i,t,f,g
def verify(path=HERE/'scratch'/'r146.txt'):
    # Outside these finite lists (2) already separates the tariffs.
    demand(all(130*147+3*(16*sum(h)+(147-48)*min(h))>3*(6079+39*sum(h))for h in C),'ten cutoff')
    demand(max(3425+5*(z+y)+23*x for x,y,z in C)==3623,'five cutoff')
    extra=json.loads((HERE/'evidence'/'branches.json').read_bytes())
    final={}
    for small,records,kind in [(False,indexed(path),'full'),(True,five_roles(),'short')]:
        old=json.loads((HERE/'evidence'/('short.json'if small else 'weighted.json')).read_bytes())
        if not small:old=old['standard']
        src={tuple(map(tuple,d[1])):d[2:5] for d in old}
        ext={tuple(map(tuple,entry['t'])):entry for entry in extra[kind]}
        hist=Counter()
        low=10**9
        for i,t,f,g in records:
            a,b,c=f
            item=ext.pop(t,None)
            method,cert,cost=src.pop(t,('local',[],0))
            check_cert(t,method,cert,small)
            if method=='forbidden':
                demand(small and item and 'forbid'in item,'bad unconditional')
                check_cert(t,'forbidden',item['forbid'],True)
                hist['forbidden']+=1;continue
            p=len(cert)
            g=max(g,(10*(a+b)+(5 if small else 10)*(c+p)+2)//3)
            if t==NORMAL:
                q=normal.verify(small)
                demand(q['incident_loss']+q['parent_loss']<40 and not p,'normal')
                demand(f==([13,13,39]if small else [39]*3) and fee(f,0,q['parent'],small)[0]==0,'normal price')
                hist['normal']+=1;continue
            if cost or item:
                b0=thin.cube(t) if small else unit_cost(t)[0]-1000
                if cost:demand(b0==cost,'old cost')
                if item and 'g'in item:demand(b0==item['g'],'new cost')
                g=max(g,b0)
                if item and 'weighted'in item:
                    demand(not small and i==0 and f==[30]*3 and b0==948,'wrong weighted candidate')
                    final['dual']=weighted(t,item['weighted'])
                    hist['weighted']+=1;continue
                hist['cube']+=1
            else:hist['projection']+=1
            m,h=fee(f,p,g,small)
            demand(m>0,'inadequate strict margin',small,i,t,f,p,g,m,h)
            low=min(low,m)
        demand(not ext and not src and hist['normal']==1 and sum(hist.values())==(606 if small else 762),'missing orbit')
        final[kind]=dict(hist=hist,min_positive=low)
    return final
if __name__=='__main__':print(verify())
