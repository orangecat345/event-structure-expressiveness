"""One restricted axis with five explicit source roles."""
from thin import *
from mixed import target,base
from itertools import product
TEMPLATES=tuple((a,b,c)for a,b,c in product(range(0,7,2),repeat=3)if b<=c)
def bill(fee,p,grid):
    a,b,c=fee
    return min(((40+z)*max(a,b)+(40+y)*min(a,b)+(46+x)*c+(40+min(x,y))*p+grid
                +(50+y)*(50+z)-target((x,y,z)),(x,y,z)) for x,y,z in TEMPLATES)
def check(fees,p,grid):
    a,b,c=fees
    # Align larger XY,XZ to smaller coefficient.
    return min(((40+y)*max(a,b)+(40+z)*min(a,b)+(46+x)*c+(40+min(x,y))*p+grid
                +(50+y)*(50+z)-target((x,y,z)),(x,y,z)) for x,y,z in TEMPLATES)
def bound(fee,p,grid):
    # Each XY and XZ fee occurs on 10 triples; YZ only on 5.
    return check(fee,p,max(grid,(10*(fee[0]+fee[1])+5*(fee[2]+p)+2)//3))
def limit():
    return max(target((x,y,z))-(50+y)*(50+z)-16*x-8*(y+z)for x,y,z in TEMPLATES)
def roles():
    collect=Counter()
    hints={}
    n=0;left=0;raw=0
    limit0=limit()
    for r in enumerate_one():
        raw+=1
        k=feature(*r)
        v=46*k[-1]+40*(k[0]+2*k[1]+k[3]+k[4])
        if v>limit0:continue
        if v<=3332:n+=1
        t=canonical(convert(r))
        if t not in hints:hints[t]=grid_for(t)
        f,g=hints[t]
        demand(v==40*sum(f[:2])+46*f[2],'bad fee')
        if bound(f,0,g)[0]<0:collect[t]+=1;left+=1
    demand(n==2056 and raw==189440,'incomplete')
    return [(t,list(hints[t][0]),hints[t][1],collect[t])for t in sorted(collect)]
if __name__=='__main__':
    a=roles()
    print(limit(),len(a),sum(x[-1]for x in a))
    rec={tuple(map(tuple,d['t'])):len(d['cert'])for d in json.loads((HERE/'evidence'/'slim.json').read_bytes())}
    low=sorted([(bound(f,rec.get(t,0),g),f,rec.get(t,0),g,t)for t,f,g,n in a])
    print(sum(m[0]<0 for m,*v in low));print(*low[:12],sep='\n')
