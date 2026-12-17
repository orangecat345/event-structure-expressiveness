"""Check local versus global swaps for every three-event language and mask."""
import sys
from pathlib import Path
from itertools import combinations,product
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'representation'))
from check import languages,dag,edges,minimum

def swaps(L,glob):
    suffix={s:frozenset(t[len(s):] for t in L if t.startswith(s)) for s in L}
    pairs=[]
    for a,b in combinations('abc',2):
        fresh=[s for s in L if a not in s and b not in s]
        if glob and any(suffix.get(s+a+b)!=suffix.get(s+b+a) or
                ((s+a in L and s+b in L) and s+a+b not in L) for s in fresh):continue
        for s in fresh:
            if s+a+b in L and suffix[s+a+b]==suffix.get(s+b+a):
                pairs.extend((s+a+b+t,s+b+a+t) for t in suffix[s+a+b])
    return pairs

def feasible(L,R,k,pairs):
    H=sorted(L,key=lambda w:(len(w),w))
    def dfs(i,size,g,u,m):
        if i==len(H):return True
        h=H[i]
        if h:
            p,a=h[:-1],h[-1]
            key=m[p],a,R&frozenset(p)
        for c in range(min(k,size+1)):
            if h and u.get(key,c)!=c:continue
            if any((h==a and m.get(b,c)!=c) or (h==b and m.get(a,c)!=c) for a,b in pairs):continue
            row={(c,a,R&frozenset(h)):h+a in L for a in 'abc' if a not in h}
            if any(g.get(x,b)!=b for x,b in row.items()):continue
            if dfs(i+1,max(size,c+1),g|row,u|({key:c} if h else {}),m|{h:c}):return True
        return False
    return dfs(0,0,{},{},{})

def census():
    cnt=Counter()
    for L in languages('abc'):
        Q=dag('abc',L)
        pairs=[swaps(L,b) for b in (True,False)]
        for bits in product([0,1],repeat=3):
            R=frozenset(a for a,b in zip('abc',bits) if b)
            bad=edges(Q,R,True)
            s=minimum(Q,R,bad,'cover')[0]
            p=minimum(Q,R,bad,'partition',s)[0]
            vals=[]
            for ii,eq in enumerate(pairs):
                if eq:cnt[('global','local')[ii]+'_eligible']+=1
                vals.append(next(k for k in range(s,p+1) if k==p or feasible(L,R,k,eq)))
            g,l=vals
            assert s<=g<=l<=p
            cnt['total']+=1
            cnt['partition_gap']+=s<p
            cnt['local_gap']+=s<l
            cnt['global_gap']+=s<g
            cnt['local_vs_partition']+=l<p
            cnt['local_vs_global']+=g<l
    assert cnt['total']==8000 and cnt['partition_gap']==203
    print(dict(cnt))
if __name__=='__main__':census()
