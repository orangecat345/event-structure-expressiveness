"""Exhaustive finite tests. No calls to an external process model checker."""
import json,sys
from collections import Counter
from itertools import combinations, product
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import probes as p
import diagnostics as d
from ytable import block
from probes import ROOT,words,diamonds,alphabet
sys.path.insert(0,str(ROOT.parent/'checks'))
from census import all_languages

E='abc'
WIRES=tuple(t+a+b for t in 'GU' for a in E for b in E if a!=b)
FULL=d.View(frozenset(WIRES))


def allsets(seq):
    for n in range(len(seq)+1):yield from map(frozenset,combinations(sorted(seq),n))


def live_contracts(E=E):
    for L in all_languages(E):
        for S in allsets(diamonds(L)):
            yield L,S


def blind_census():
    counts=Counter()
    for source in live_contracts():
        p.pointwise(E,source)
        got,queries=p.recover(E,p.meter(E,source))
        assert got==source
        counts.update(queries)
        counts['distinct']+=1
        counts['anchored']+=int(p.anchored(*source)[-1] is not None)
    assert counts['distinct']==2369
    unmarked=(words(['ab','ba']),frozenset())
    marked=(unmarked[0],diamonds(unmarked[0]))
    for t in live_contracts('ab'):
        assert p.cost(*p.sync('ab',unmarked,t))==p.cost(*p.sync('ab',marked,t))
    return dict(counts)


def with_views():
    """Actual solver calls cached by the restricted tester and fixed interface."""
    @lru_cache(None)
    def price(E,L,D,tags,v):
        z=d.solve(E,L,D,dict(tags),v)
        d.verify(E,L,D,z,v)
        return len(set(z.values()))
    count=Counter()
    for source in live_contracts():
        L,S=source
        for v in (d.View(),FULL):
            def ask(t):
                X,T=d.compose(source,t)
                count['queries']+=1
                return price(E,X,T,tuple(sorted((w,t.tag[w]) for w in X)),v)
            got=d.recover(E,ask)
            assert got==(L,S,v.profile(d.relevant(E,L)))
            count['contracts_with_view']+=1
    count['solved']=price.cache_info().misses
    return dict(count)


def exact_menus():
    """Check simultaneous requirements and recover all menu prices of a small model."""
    L=words(['ab','ba'])
    source=L,diamonds(L)
    entries=[(0,()),(2,('Gab',)),(3,('Uab',)),(7,('Gab','Uab'))]
    menus=[(fee,d.View(frozenset(w))) for fee,w in entries]
    group=list(d.relevant('ab',L))
    profile={v:v.profile(group) for fee,v in menus}
    assert len(group)==4
    table=[]
    for R in allsets(group):
        test=d.read_test('ab',sorted(R))
        base=len(test.base)-len(R)
        costs=[]
        for fee,v in menus:
            observed=d.measure(source,test,v,explicit=len(R)<=1)
            assert observed==base+len(R-profile[v])
            costs.append((observed,fee))
        # No floating point: raising the entire price to the 512th power.
        value=min(K**512 * 2**fee for K,fee in costs)
        assert base**512 * 2**7 < (base+1)**512
        truth=min((c for c,v in menus if R<=profile[v]),default=None)
        inferred=next((fee for fee in range(8) if base**512*2**fee==value),None)
        assert inferred==truth
        table.append({'requirements':[i for i,r in enumerate(group) if r in R],
                      'base':base,'recovered':inferred})
    return table


def all_masks(extended):
    L=words(['abc','acb','bca'])
    S=diamonds(L)
    source=L,S
    tests=list(d.relevant(E,L))
    fixtures=[(row,d.read_test(E,[row])) for row in tests]
    counts=Counter()
    seen=set()
    for bits in allsets(WIRES):
        v=d.View(bits)
        matrix=v.profile(tests)
        seen.add(matrix)
        counts['masks']+=1
        # Entries that address other public events still constrain all rows.
        if extended or len(bits) in (0,1,11,12):
            for row,test in fixtures:
                assert d.measure(source,test,v)==len(test.base)-int(row in matrix)
            counts['evaluated_read_menus']+=1
        if extended or len(bits) in (0,1,11,12):
            for T in (frozenset(),S):
                q=d.measure((L,T),d.diamond_test(E,'a','b','c'),v)
                assert q==9+int(bool(T))
    counts['different_profiles']=len(seen)
    counts['requirements']=len(tests)
    return dict(counts)


def explicit():
    counts=Counter()
    for expr in [('ab','ba'),('cab','cba'),('b','dab','dba','dbc','dc')]:
        L=words(expr)
        E=alphabet(L)
        D=diamonds(L)
        all_flags=frozenset(t+a+b for t in 'GU' for a in E for b in E if a!=b)
        for v in (d.View(),d.View(all_flags)):
            for row in D:
                test=d.diamond_test(E,*row)
                full,marks=test.materialize()
                counts['full_prefixes']+=2*len(full)
                counts['full_marks']+=len(marks)
                for S in (frozenset(),D):
                    cost=d.measure((L,S),test,v,True)
                    assert cost==len(row[0])+8+int(row in S)
    for t in range(7):
        for k in range(1,65):block(k,t)
    counts['Y_prefix_blocks']=7*64
    return dict(counts)


def report(extended=False):
    result={}
    for fn in [blind_census,with_views,explicit]:
        out=fn()
        result[fn.__name__]=out
        print(fn.__name__,json.dumps(out,sort_keys=True),flush=True)
    result['menus']=exact_menus()
    print('16 bundles of simultaneous permission requirements, exact prices verified',flush=True)
    result['Y_masks']=all_masks(extended)
    print('Y',json.dumps(result['Y_masks'],sort_keys=True),flush=True)
    for name,expr in [('Z',['b','dab','dba','dbc','dc']),('Y',['abc','acb','bca'])]:
        result[name]=p.direct(expr,None)
    return result


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    extended='--extended' in sys.argv
    data=report(extended)
    path=ROOT/'evidence.json'
    if '--write' in sys.argv:
        assert not extended
        path.write_bytes((json.dumps(data,indent=2,sort_keys=True)+'\n').encode())
    expected=json.loads(path.read_text())
    if extended:
        assert data['Y_masks']['evaluated_read_menus']==4096
        data['Y_masks']['evaluated_read_menus']=expected['Y_masks']['evaluated_read_menus']
    assert json.loads(json.dumps(data))==expected
