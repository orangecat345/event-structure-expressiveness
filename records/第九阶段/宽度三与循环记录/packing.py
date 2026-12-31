"""Small-case charges for the 52 mutually non-cofacial representatives lemma."""
from itertools import combinations, product
from anchors import SKELETON,PRE,TER,ACTIVE,DUAL,physical,distinct
from reference import demand
from corner import conflict_table
from collections import Counter

def check():
    n=0;h=Counter()
    for k in range(16):
        fam=[[physical(t,k)for t in z] for z in SKELETON]
        for S,j in [(TER,1),(DUAL,0)]:
            for a,b in combinations(S,2):
                demand(distinct(fam[a][j],fam[b][j]),'unseparated fixed anchors',a,b,j)
                n+=1
        for i in ACTIVE:
            for j in ([0,1] if i in PRE else [1]):
                neighbours=[a for a in DUAL-{i} if not distinct(fam[i][j],fam[a][0])]
                demand(len(neighbours)<=1,'dirty line touches multiple good neighbours')
                h[len(neighbours)]+=1
    masks=conflict_table()['allowed_masks']
    # Lines: h1=1010, v1=1100, h0=0101, v0=0011.
    L=(10,12,5,3)
    for i,j in combinations(range(4),2):
        demand(any((t&L[i]==L[i] and t&L[j]==L[j])for t in masks)==(i==0 and j==1),'mask',i,j)
    demand(all(a&b for a,b in combinations((10|12,5,3),2)),'good intersection')
    bills=[]
    for p,q in product((1,2),repeat=2):
        fee=p*(q+1)+(p+1)*q
        bad=(p+1)*(q+1)-1 if p+q>2 else 0
        gain=52*(fee-4)-2*9*bad
        demand(gain>=0 and (gain==0)==(p==q==1),'bad compensation')
        bills.append((p,q,fee,bad,gain))
    return dict(separated=n,neighbours=dict(h),bills=bills,excess_credit=52-2*16,
                tagged=50*52,forty=40*50*52,secondary=40*10*52,
                active=52*(100+16),lower=52*(50**2+16))
if __name__=='__main__':print(check())
