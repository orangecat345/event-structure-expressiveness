"""One or two axes carrying only five required roles. The sixth index
stands for a high precursor routed to the same (duplicated) endpoint."""
from check_surface import *
from linecost import coverfee
from onefork import enumerate_one,feature
from itertools import combinations,product
from functools import lru_cache
SHORT=(0,1,4,5,6)
ALL=tuple(range(10))
def convert(q):
    a,b,c=q
    return a*2,b*2,c
def pencils():
    for t in enumerate_one():
        k=feature(*t)
        v=46*k[-1]+40*(k[0]+2*k[1]+k[3]+k[4])
        if v<=3332:yield v,convert(t)
def grid_for(t,small=1):
    out=[]
    types=[SHORT if i<small else ALL for i in range(3)]
    for (p,w),(i,j,k) in zip(axes(*t),AX):
        out.append({(a,b):cell(a>=4,b>=4,*forbidden(p,w,a,b)[:2])for a,b in product(types[i],types[j])})
    fees=[sum(r.values()) for r in out]
    rest=sum(max(out[n][q[i],q[j]]for n,(i,j,k)in enumerate(AX))for q in product(*types))
    return fees,rest
def costs(t):
    f,v=grid_for(t)
    return 40*(f[0]+f[1])+46*f[2],v
def canonical(t):
    a,b,c=t
    rows=[]
    for swap in (0,1):
        if swap:a,b,c=b,a,transpose(c)
        for h,k in CORNERS:
            def transbit(x,u,v):return sum(1<<(i^(2*u+v))for i in sub(x,4))
            rows.append((tuple(transbit(a[i^h],0,h)for i in range(4)),tuple(transbit(b[i^k],0,k)for i in range(4)),tuple(transbit(c[i^(2*h+k)],h,k)for i in range(4))))
    return min(rows)
def compressed():
    H=Counter()
    sols={}
    for v,t in pencils():
        tag=canonical(t)
        if tag not in sols:sols[tag]=costs(tag)
        h,w=sols[tag]
        demand(h==v,'wrong cost',t,tag,v,h,w)
        H[tag]+=1
    return sorted((h+w,t,h,w,H[t])for t,(h,w) in sols.items() if h+w<=3332)
def cube(t):
    z=tuple(axes(*t))
    v=0
    for i,j,k in product((0,1,4,6),(0,1,2,3,4,6,8,9),(0,1,2,3,4,6,8,9)):
        v+=coverfee(z,(i,j,k))<<((i==4)+(j in (4,6))+(k in(4,6)))
    return v-500
def verify():
    from power import horizon
    rows=compressed()
    record=json.loads((HERE/'evidence'/'slim.json').read_text(encoding='utf8'))
    demand(len(record)==len(rows)==62 and sum(x[-1]for x in rows)==410,'bad orbit cover')
    narrow=[]
    total=0
    for idx,((initial,t,fee,rest,q),a) in enumerate(zip(rows,record)):
        demand(tuple(map(tuple,a['t']))==t and a['n']==q and a['mode']=='local','certificate key')
        demand(all(x[0]in SHORT for x in a['cert']),'unsupported X')
        local(t,a['cert'])
        total+=len(a['cert'])
        count=fee+rest+40*len(a['cert'])
        if a['cube']:
            u=cube(t)
            count=fee+u+40*len(a['cert'])
            if count<=3332:
                demand(t==((7,)*4,)*3 and not a['cert'],'unexpected gap')
                # If any planar cover has excess, it costs at least 40.
                # Otherwise both low single predecessors on each axis
                # must lift the cheapest pairs into all eight cells.
                p=horizon(tuple(axes(*t)),(4,4,4))
                demand(p[0]==3 and p[7]==4,'required lifts',p)
                count+=min(40,8*(p[7]-p[0]))
            narrow.append((idx,fee,rest,u,len(a['cert']),count))
        demand(count>3332,'not enough',idx,count)
    return dict(orbits=len(rows),covered=sum(x[-1]for x in rows),certificates=total,
                narrow=narrow,strict_lower=130833)

if __name__=="__main__":
    print(verify())
