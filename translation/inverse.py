"""Reverse tests. All event identities in the input language are live."""
from itertools import combinations,product
from translate import alphabet,diamonds,words


def unfold(E,allowed):
    L={''}
    for k in range(len(E)):
        L.update({w+e for w in L if len(w)==k for e in E if e not in w and allowed(w,e)})
    return frozenset(L)


def tables(L):
    rows={}
    for w in L:
        C=frozenset(w)
        enabled={e for e in alphabet(L) if w+e in L}
        if C in rows and rows[C]!=enabled:return None
        rows[C]=enabled
    return rows


def prime(L):
    E=alphabet(L)
    pred={e:set.intersection(*(set(w[:w.index(e)]) for w in L if e in w)) for e in E}
    conflicts={e:{f for f in E if not any(e in w and f in w for w in L)} for e in E}
    if unfold(E,lambda w,e:pred[e]<=set(w) and not conflicts[e]&set(w))!=L:return None
    covers={a+b for b in E for a in pred[b] if not any(a in pred[c] for c in pred[b])}
    minimal={a+b for a,b in combinations(E,2) if b in conflicts[a]
             and not conflicts[b]&pred[a] and not conflicts[a]&pred[b]}
    return covers,minimal


def bundle(L,kind):
    """Strongest blockers and hit constraints valid on this language."""
    assert kind in ('BES','EBES','DES')
    E=alphabet(L)
    past={e:[set(w) for w in L if w+e in L] for e in E}
    block={e:{x for x in E if x!=e and all(x not in S for S in past[e])} for e in E}
    if kind!='EBES':
        block={e:{x for x in block[e] if e in block[x]} for e in E}
    clauses={}
    for e in E:
        clauses[e]=[]
        for n in range(1,len(E)):
            for row in combinations(E.replace(e,''),n):
                X=set(row)
                if kind!='DES' and any(not (X-{x})<=block[x] for x in X):continue
                if all(X&S for S in past[e]) and not any(Y<=X for Y in clauses[e]):
                    clauses[e].append(X)
    result=unfold(E,lambda w,e:not set(w)&block[e] and all(set(w)&X for X in clauses[e]))
    if result==L:return block,clauses
    return None


def as_events(L,D):
    # Native marking convention here = all future-preserving diamonds.
    return {'PES':prime(L) is not None and D==diamonds(L),
            'CDES':tables(L) is not None and D==diamonds(L),
            **{kind:bundle(L,kind) is not None and D==diamonds(L)
               for kind in ('BES','EBES','DES')}}


def prime_instances(E):
    """Independent generation from pair statuses before deriving any words."""
    pairs=list(combinations(E,2))
    for signs in product(range(4),repeat=len(pairs)):
        pred={x:set() for x in E}
        clash={x:set() for x in E}
        for (x,y),s in zip(pairs,signs):
            if s==1:pred[x].add(y)
            if s==2:pred[y].add(x)
            if s==3:
                clash[x].add(y)
                clash[y].add(x)
        if any(not pred[y]<=pred[x] or not clash[y]<=clash[x] for x in E for y in pred[x]):continue
        L=unfold(E,lambda w,e:pred[e]<=set(w) and not clash[e]&set(w))
        assert alphabet(L)==E
        yield L
