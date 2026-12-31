"""Width-three saturation charge at a 52-face centre. No optimiser."""
from profiles import SATS,score
from onefork import aggregate
from reference import demand
from itertools import product
from collections import Counter
def bounds():
    minima={}
    for p in product(range(1,15),repeat=4):
        n=sum(t not in SATS for t in p)
        f=score(p)[0]
        minima[n]=min(f,minima.get(n,f))
        demand(min(50,f)>=16+4*n,'bad unsaturated penalty',p,f)
    demand(minima=={4:34,3:29,2:24,1:20,0:16},minima)
    hist,pr=aggregate()
    demand(sum(hist.values())==189440,'single fork')
    charge=min((41*min(h[-1],50)+45*min(h[2],h[5]),h)for h in hist)
    demand(charge[0]==836,'one fixed directed face',charge)
    # An actual fork gives 2 signs. If neither of two intersecting
    # tags is isolated we need only saturation at one endpoint.
    flags=[]
    for a,b in product(range(1,8),repeat=2):
        if a&b:continue
        demand(min(a.bit_count(),b.bit_count())==1,'tag capacity')
        flags.append((a,b))
    for e,t,d in product(range(13),repeat=3):
        if d<2 or e+t+d>12:continue
        if e>=9:
            demand(t<=1,'singletons')
            # Each of two distinct repeated points is in one common
            # non-private face. This costs at least one shared endpoint.
            demand(e> (t+4*t+2*d-1),'non-private chart budget',e,t,d)
    charges=[]
    for n in range(5):
        # Two usable endpoint types on either axis. A lost type
        # means both entries of the corresponding row/column are unsaturated.
        v2=88*(16+4*n)+71*(4-n)
        v=v2//2
        demand(v>=846,'overlap bill',n,v)
        charges.append(v)
    return dict(unsaturated_minima=minima,single_fork=charge[0],one_witness=pr[charge[1]],
        disjoint_nonempty_subsets=len(flags),without_isolated=charges,
        upper=52*2516,one_direction_lower=52*2500+charge[0],
        no_isolated_direction_lower=52*2500+int(min(charges)))
if __name__=='__main__':print(bounds())
