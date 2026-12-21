"""Exhaustive three-identity comparison. Import the same ES editions as the first paper."""
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import sys,json
import importlib.util
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'checks'))
from census import all_languages,bundles,context,dynamic_tables,follow,symmetric_shrink,words
spec=importlib.util.spec_from_file_location("order_census",ROOT.parent/'concurrency'/'census.py')
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
E='abc'


def prime(L):
    # Strictly labelled prime structures: each of the three events must occur.
    live=set(''.join(L))
    if live!=set(E): return False
    pred={e:set.intersection(*(set(w[:w.index(e)]) for w in L if e in w)) for e in E}
    forbid={e:{f for f in E if not any(e in w and f in w for w in L)} for e in E}
    return follow(E,[{w for w in words(E.replace(e,'')) if pred[e]<=set(w)
                      and not forbid[e].intersection(w)} for e in E])==L


def populations():
    space=set(all_languages(E))
    sets={'PES_live':{L for L in space if prime(L)}}
    for kind in ['BES','DES','EBES']:
        sets[kind]=bundles(E,kind)
    sets['SES']=symmetric_shrink(E)
    for mode in ('grow','dynamic'):
        sets[mode]={follow(E,t) for t in product(*(dynamic_tables(E,e,mode) for e in E))}
    sets['CDES']={L for L in space if context(L) is not None}
    assert sets['PES_live']<=sets['BES']<=sets['EBES']<=sets['CDES']
    assert sets['SES']==sets['DES']
    sets['Guarded']=sets['CSP_ext']=sets['PA_delta']=space
    return sets


def tree(L):
    # Generate a finite deterministic tree of guarded alternatives.
    def visit(w):
        return tuple((e,visit(w+e)) for e in E if w+e in L)
    return visit('')


def emit(t,style):
    op,sep,dead=(' -> ',' [] ','STOP') if style=='CSP' else (' . ',' + ','delta')
    if not t: return dead
    return '('+sep.join(e+op+emit(sub,style) for e,sub in t)+')'


def interpret(text,style):
    """Parse the emitted fragment and compute prefix traces by its transition rules."""
    op,sep,dead=('->','[]','STOP') if style=='CSP' else ('.','+','delta')
    tok=iter(text.replace('(',' ( ').replace(')',' ) ').split())
    def term():
        start=next(tok)
        if start==dead: return {''}
        assert start=='('
        rows={}
        while True:
            e=next(tok)
            assert e in E and e not in rows and next(tok)==op
            rows[e]=term()
            more=next(tok)
            if more==')':break
            assert more==sep
        return {''}|{e+w for e,r in rows.items() for w in r}
    L=term()
    assert next(tok,None) is None
    return frozenset(L)


def cost(L,canonical):
    """Minimal number of codes. The environment supplies freshness, no other flags."""
    ordered=sorted(L,key=lambda w:(len(w),w))
    def key(w):
        if not canonical:return w
        return (frozenset(w),frozenset(v[len(w):] for v in L if v.startswith(w)))
    order={}
    for w in ordered:order.setdefault(key(w),w)
    def trial(k):
        def dfs(i,used,colors,answers,updates):
            if i==len(ordered):return colors
            w=ordered[i]
            forced=set()
            if w:
                t=colors[w[:-1]],w[-1]
                if t in updates:forced.add(updates[t])
            rep=order[key(w)]
            if rep!=w:forced.add(colors[rep])
            if len(forced)>1:return None
            for z in (forced or range(min(k,used+1))):
                g={(z,e):w+e in L for e in E if e not in w}
                if any(answers.get(a,b)!=b for a,b in g.items()):continue
                hit=dfs(i+1,max(used,z+1),colors|{w:z},answers|g,
                        updates|({t:z} if w else {}))
                if hit is not None:return hit
            return None
        return dfs(0,0,{},{},{})
    for k in range(1,len(order)+1):
        z=trial(k)
        if z is not None:
            for u,v in combinations(ordered,2):
                if canonical and key(u)==key(v):assert z[u]==z[v]
                if z[u]!=z[v]:continue
                for e in set(E)-set(u+v):
                    assert (u+e in L)==(v+e in L)
                    if u+e in L:assert z[u+e]==z[v+e]
            return k
    raise AssertionError(L)


def report():
    sets=populations()
    data={}
    for L in sets['Guarded']:
        t=tree(L)
        for style in ('CSP','PA'):
            assert interpret(emit(t,style),style)==L
        low,high=cost(L,False),cost(L,True)
        pairs=old.swaps(L,False)
        middle=next(k for k in range(low,high+1) if old.feasible(L,frozenset(),k,pairs))
        Q=old.dag(E,L)
        bad=old.edges(Q,frozenset(),True)
        assert low==old.minimum(Q,frozenset(),bad,'cover')[0]
        assert high==old.minimum(Q,frozenset(),bad,'partition',low)[0]
        data[L]=(low,middle,high)
    rows={}
    for name,langs in sets.items():
        hist=Counter(data[w] for w in langs)
        rows[name]={'languages':len(langs),'local':sum(c for (a,t,b),c in hist.items() if a<t),
                    'canonical':sum(c for (a,t,b),c in hist.items() if a<b),
                    'cost_triples':{','.join(map(str,k)):hist[k] for k in sorted(hist)}}
    def witnesses():
        for a,t0,b in sorted(set(data.values())):
            if a==b:continue
            L=min((w for w in data if data[w]==(a,t0,b)),key=lambda w:(len(w),sorted(w)))
            yield {'cost':[a,t0,b],'words':sorted(L),'models':[n for n,F in sets.items() if L in F],
                   'CSP':emit(tree(L),'CSP'),'PA':emit(tree(L),'PA')}
    return {'rows':rows,'witnesses':list(witnesses())}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    data=report()
    for name,row in data['rows'].items():print(name,row['languages'],row['local'],row['canonical'])
    path=ROOT/'model_results.json'
    if sys.argv[1:]==['--write']:
        path.write_bytes((json.dumps(data,indent=2)+'\n').encode())
    assert data==json.loads(path.read_text())
