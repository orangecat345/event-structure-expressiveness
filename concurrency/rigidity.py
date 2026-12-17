"""Audit saturated anchor certificates over all three-event instances and both witnesses."""
from census import languages,dag,edges,minimum,swaps,Counter,product,combinations
from square import GLOBAL,L as local

def maps(E,L,gview,uview,k,anchors):
    H=sorted(L,key=lambda s:(len(s),s))
    def dfs(i,mem,G,U):
        if i==len(H):
            yield mem
            return
        h=H[i]
        if h:
            p,a=h[:-1],h[-1]
            key=mem[p],a,frozenset(p)&uview[a]
        for c in range(k):
            if h in anchors and anchors.index(h)!=c:continue
            if h and U.get(key,c)!=c:continue
            row={(c,a,frozenset(h)&gview[a]):h+a in L for a in E if a not in h}
            if any(G.get(x,b)!=b for x,b in row.items()):continue
            yield from dfs(i+1,mem|{h:c},G|row,U|({key:c} if h else {}))
    yield from dfs(0,{},{},{})

def report():
    cnt=Counter()
    for L in languages('abc'):
        Q=dag('abc',L)
        pairs=swaps(L,False)
        for bits in product([0,1],repeat=3):
            R=frozenset(a for a,b in zip('abc',bits) if b)
            bad=edges(Q,R,True)
            k=minimum(Q,R,bad,'cover')[0]
            cnt['total']+=1
            base=next((t for t in combinations(Q,k) if all(e in bad for e in combinations(t,2))),None)
            if base is None:continue
            cnt['saturated']+=1
            if '' in base:cnt['root']+=1
            views=dict.fromkeys('abc',R)
            codes=list(maps('abc',L,views,views,k,base))
            assert codes
            forced={h for h in L if all(m[h]==codes[0][h] for m in codes)}
            if len(codes)==1:cnt['unique']+=1
            if pairs:cnt['eligible']+=1
            split=not any(all(m[a]==m[b] for a,b in pairs) for m in codes)
            if split:
                cnt['split']+=1
                if '' in base:cnt['root_split']+=1
                groups=[{h} for h in L]
                for a,b in pairs:
                    x=next(g for g in groups if a in g)
                    y=next(g for g in groups if b in g)
                    if x!=y:groups.remove(y);x.update(y)
                common=max(min(len({m[h] for h in g}) for m in codes) for g in groups)
                if common>=2:cnt['common_split']+=1
                if '' in base and common>=2:cnt['root_common']+=1
                nontriv=[g for g in groups if len(g)>1]
                upper=min(max(len({m[h] for h in g}) for g in groups) for m in codes)
                if '' in base and upper==common:cnt['exact_root']+=1
                if '' in base and common==1:
                    assert len(nontriv)==2
                    assert min(sum(len({m[h] for h in g}) for g in nontriv) for m in codes)==3
                    assert upper==2
                    cnt['mixed']+=1
                if '' in base and common==2 and upper==2:cnt['exact_two']+=1
                if '' not in base:
                    cliques=[t for t in combinations(Q,k) if all(p in bad for p in combinations(t,2))]
                    points={x for t in cliques for x in t}
                    def pinned(h):
                        return any(h[:i] in points for i in range(len(h)+1))
                    forced_pairs=[(a,b,x,y) for g in nontriv for a,b in combinations(sorted(g),2)
                         if pinned(a) and pinned(b) for t in cliques for x in t for y in t
                         if x!=y and all(z[a]==z[x] and z[b]==z[y] for z in codes)]
                    if forced_pairs:
                        cnt['unrooted_exact']+=1
                        assert upper==k==2
                    else:
                        one=[(a,b,x,y) for g in nontriv for a,b in product(sorted(g),repeat=2)
                             if pinned(a) for t in cliques for x in t for y in t
                             if x!=y and all(z[a]==z[x] and z[b]==z[y] for z in codes)]
                        assert one and k==upper==2
                        cnt['one_pinned']+=1
                    print('unrooted',sorted(L),sorted(R),(forced_pairs or one)[:1])
                if max(len(g) for g in groups)==2:cnt['pairs_only']+=1
            proof=any(codes[0][a]!=codes[0][b] and
                      all(h[:i] in forced for h in (a,b) for i in range(len(h)+1)) for a,b in pairs)
            if proof:
                assert split
                cnt['prefix_proof']+=1
                if len(codes)==1:cnt['unique_split']+=1
    assert (cnt['total'],cnt['saturated'],cnt['root'],cnt['split'],cnt['root_split'],
            cnt['exact_two'],cnt['mixed'])==(8000,7818,6964,105,96,90,6)
    assert cnt['unrooted_exact']==6 and cnt['one_pinned']==3
    print(dict(cnt))
    for E,S in [('abc',local),('abcd',GLOBAL)]:
        gv=dict.fromkeys(E,frozenset())
        if len(E)==4:gv.update(a=set(E),b=set(E),d={'a'})
        out=list(maps(E,S,gv,dict.fromkeys(E,frozenset()),2,('','b')))
        print(E,len(out),out[0])
        assert len(out)==1 and out[0]['cab']!=out[0]['cba']

if __name__=='__main__':report()
