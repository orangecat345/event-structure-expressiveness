"""Finite survey of named singleton languages. Pure Python, no sampling."""
from itertools import combinations, permutations, product
from pathlib import Path
import json

def powerset(xs):
    xs=tuple(xs)
    return [frozenset(t) for k in range(len(xs)+1) for t in combinations(xs,k)]

def all_languages(E):
    if not E:
        yield frozenset([''])
        return
    opts=[[frozenset()]+[frozenset(a+w for w in L) for L in all_languages(E.replace(a,''))] for a in E]
    for branches in product(*opts):
        yield frozenset(['']).union(*branches)

def follow(E,tables):
    L={''}
    for k in range(len(E)):
        L.update({w+e for w in L if len(w)==k for e,table in zip(E,tables) if e not in w and w in table})
    return frozenset(L)

def words(E):
    return [''.join(v) for k in range(len(E)+1) for v in permutations(E,k)]

def bundles(E,kind):
    # BES and DES use symmetric conflict. DES drops bundle stability.
    out=set()
    for blockers in product(*(powerset(set(E)-{e}) for e in E)):
        block=dict(zip(E,blockers))
        if kind!='EBES' and any(e not in block[f] for e in E for f in block[e]):continue
        options=[]
        for e in E:
            xs=E.replace(e,'')
            legal=[X for X in powerset(xs) if X and
                   (kind=='DES' or all(X-{x}<=block[x] for x in X))]
            tables={frozenset()} # self-prerequisite, permitting dead occurrences
            for required in powerset(legal):
                tables.add(frozenset(w for w in words(xs) if not block[e].intersection(w)
                                     and all(X.intersection(w) for X in required)))
            options.append(tables)
        for t in product(*options):out.add(follow(E,t))
    return out

def possible_edges(E,c,t,mode):
    # AKPN Def. 6.1 under its Fig. 9 convention: opposite edits by
    # distinct modifiers may address the same edge. c=t is allowed.
    xs=sorted(set(E)-{c,t})
    choices={'grow':[0,1],'shrink':[-1,0],'dynamic':[-1,0,1]}[mode]
    for ops in product(choices,repeat=len(xs)):
        for initial in (False,True):
            if 1 in ops and -1 not in ops and initial:continue
            if -1 in ops and 1 not in ops and not initial:continue
            yield initial,dict(zip(xs,ops))

def dynamic_tables(E,t,mode):
    W=words(E.replace(t,''))
    combined={frozenset(W)}
    for c in E:
        edges=set()
        for initial,updates in possible_edges(E,c,t,mode):
            def allowed(w):
                present=initial
                for a in w:
                    op=updates.get(a,0)
                    if op:present=op==1
                return not present or c in w
            edges.add(frozenset(w for w in W if allowed(w)))
        combined={a&b for a in combined for b in edges}
    return combined

def symmetric_shrink(E):
    # SES also has a static symmetric conflict relation.
    result=set()
    base={t:dynamic_tables(E,t,'shrink') for t in E}
    for conflict in powerset(combinations(E,2)):
        opts=[]
        for t in E:
            forbidden={a for x in conflict if t in x for a in x if a!=t}
            opts.append({frozenset(w for w in row if not forbidden.intersection(w)) for row in base[t]})
        for t in product(*opts):result.add(follow(E,t))
    return result

def context(L):
    succ={}
    for w in L:
        s=frozenset(w)
        row={u[-1] for u in L if u and u[:-1]==w}
        if s in succ and succ[s]!=row:return None
        succ[s]=row
    return succ

def census(E):
    space=set(all_languages(E))
    sets={'all':space}
    sets['CDES']=set()
    for L in space:
        rows=context(L)
        if rows is not None:
            # Full-context construction: omitted rows require the target itself.
            ts=[{w for w in words(E.replace(e,'')) if e in rows.get(frozenset(w),set())} for e in E]
            assert follow(E,ts)==L
            sets['CDES'].add(L)
    for kind in ['BES','EBES','DES']:
        sets[kind]=bundles(E,kind)
    for mode in ['grow','dynamic']:
        options=[dynamic_tables(E,e,mode) for e in E]
        sets[mode]={follow(E,t) for t in product(*options)}
    sets['SES']=symmetric_shrink(E)
    assert sets['SES']==sets['DES']
    assert sets['BES']<=sets['EBES']<=sets['CDES']<=space
    assert sets['BES']<=sets['DES']<=sets['CDES']
    assert sets['grow']<=sets['CDES'] and sets['grow']<=sets['dynamic']<=space
    if len(E)==3:
        cap=frozenset(w for w in words(E) if len(w)<=2)
        assert cap in sets['CDES'] and cap not in sets['dynamic']|sets['EBES']
        assert len(space)==1000 and len(sets['EBES'])==182 and len(sets['CDES'])==560
    return {'counts':{k:len(v) for k,v in sets.items()},
            'ordered_set_differences':{a:{b:len(x-y) for b,y in sets.items()} for a,x in sets.items()}}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    fig9=follow('adct',[{w for w in words('adct'.replace(t,'')) if
          t!='t' or 'c' in w or w.rfind('a')<=w.rfind('d')} for t in 'adct'])
    assert 'adt' in fig9 and 'dat' not in fig9 and context(fig9) is None
    data={E:census(E) for E in ('a','ab','abc')}
    out=json.dumps(data,indent=2,sort_keys=True)+'\n'
    p=Path(__file__).with_name('census.json')
    if p.exists():assert p.read_text()==out
    else:p.write_bytes(out.encode())
    print(data['abc'])
