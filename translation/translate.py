"""Finite distinct occurrences. Semantics are pairs (prefix language, marked diamonds)."""
from functools import lru_cache
from itertools import combinations
import argparse
import json


def subsets(seq):
    seq=sorted(seq)
    for n in range(1,len(seq)+1):
        yield from map(''.join,combinations(seq,n))


def alphabet(L):
    return ''.join(sorted(set(''.join(L))))


def project(w,A):
    return ''.join(x for x in w if x in A)


def words(expr):
    assert expr and all(len(w)==len(set(w)) for w in expr)
    return frozenset(w[:i] for w in expr for i in range(len(w)+1))


def enabled(L,w):
    return ''.join(e for e in alphabet(L) if w+e in L)


def diamonds(L):
    residual={w:frozenset(v[len(w):] for v in L if v.startswith(w)) for w in L}
    return frozenset((w,a,b) for w in L for a,b in combinations(enabled(L,w),2)
                     if w+a+b in L and residual[w+a+b]==residual.get(w+b+a))


def validate(L,D):
    assert L and words(L)==L and D<=diamonds(L)


def projection(L,A):
    return frozenset(project(w,A) for w in L)


def obligations(L,D):
    """Rows are events, non-independent co-enabled pairs and minimal illegal prefixes."""
    E=alphabet(L)
    marked={a+b for _,a,b in D}
    required={a+b for w in L for a,b in combinations(enabled(L,w),2) if (w,a,b) not in D}
    border={w+e for w in L for e in E if e not in w and w+e not in L}
    universe={('event',x) for x in E}|{('dependent',ab) for ab in required}|{
        ('forbid',u) for u in border}
    columns={}
    for A in subsets(E):
        if any(a in A and b in A for a,b in marked):continue
        local=projection(L,A)
        columns[A]={('event',x) for x in A}|{
            ('dependent',ab) for ab in required if set(ab)<=set(A)}|{
            ('forbid',u) for u in border if project(u,A) not in local}
    return universe,columns


def minimum(universe,columns):
    """Exact weighted set cover. Cost is the sum of the alphabet sizes."""
    @lru_cache(None)
    def opt(R):
        if not R:return (0,())
        r=min(R,key=lambda e:(sum(e in S for S in columns.values()),e))
        cand=[]
        for A,S in columns.items():
            if r in S:
                c,T=opt(R-S)
                cand.append((len(A)+c,tuple(sorted(T+(A,)))))
        return min(cand)
    return opt(frozenset(universe))


def flat(L,D):
    validate(L,D)
    universe,columns=obligations(L,D)
    gap=universe.difference(*columns.values())
    if gap:return None,sorted(gap)
    _,family=minimum(universe,columns)
    return family,[]


def execute(L,family,acp=False,local=None):
    """Compose local prefix automata by CSP synchronisation or ACP partial offers."""
    if local is None:local=[projection(L,A) for A in family]
    assert len(local)==len(family)
    E=''.join(sorted(set(''.join(family))))
    for A,P in zip(family,local):
        assert P==words(P) and set(alphabet(P))<=set(A)
    people={e:frozenset(i for i,A in enumerate(family) if e in A) for e in E}
    assert all(people.values())
    todo=[('',('',)*len(family))]
    result=set()
    marks=set()
    while todo:
        w,state=todo.pop()
        result.add(w)
        offers=[{e for e in family[i] if s+e in local[i]} for i,s in enumerate(state)]
        if acp:
            # Process i offers (e,{i}). Interleaving and communicating merges.
            partial=set()
            for i,row in enumerate(offers):
                singles={(e,frozenset([i])) for e in row}
                joins={(e,S|T) for e,S in partial for f,T in singles if e==f and not S&T}
                partial=partial|singles|joins
            acts=[e for e in E if (e,people[e]) in partial]
        else:
            acts=[e for e in E if all(e in offers[i] for i in people[e])]
        for a,b in combinations(acts,2):
            if not people[a]&people[b]:marks.add((w,a,b))
        for e in acts:
            assert e not in w
            todo.append((w+e,tuple(s+e if i in people[e] else s for i,s in enumerate(state))))
    return frozenset(result),frozenset(marks)


def splits(E):
    for A in subsets(E):
        if E[0] in A and A!=E:yield A,''.join(x for x in E if x not in A)


def restrict(L,D,A,parallel):
    if parallel:
        return projection(L,A),frozenset((project(w,A),a,b) for w,a,b in D if a in A and b in A)
    return (frozenset(w for w in L if not w or w[0] in A),
            frozenset((w,a,b) for w,a,b in D if (w[0] in A if w else a in A and b in A)))


def join(left,right,parallel):
    X,S=left
    Y,T=right
    if not parallel:
        assert not set(enabled(X,''))&set(enabled(Y,''))
        return X|Y,S|T
    A,B=alphabet(X),alphabet(Y)
    assert not set(A)&set(B)
    L=set()
    D=set()
    todo=['']
    while todo:
        w=todo.pop()
        L.add(w)
        x,y=project(w,A),project(w,B)
        acts=sorted(enabled(X,x)+enabled(Y,y))
        for a,b in combinations(acts,2):
            if ((a in A)!=(b in A) or (x,a,b) in S or (y,a,b) in T):D.add((w,a,b))
        todo.extend(w+e for e in acts)
    return frozenset(L),frozenset(D)


@lru_cache(None)
def pure(L,D):
    """Inverse for disjoint-initial choice, visible prefix and disjoint interleaving."""
    validate(L,D)
    starts=enabled(L,'')
    if not starts:return ('stop',)
    if len(starts)==1:
        sub=pure(frozenset(w[1:] for w in L if w),
                 frozenset((w[1:],a,b) for w,a,b in D))
        return None if sub is None else ('prefix',starts,sub)
    for par,letters in [(False,starts),(True,alphabet(L))]:
        for A,B in splits(letters):
            x,y=[restrict(L,D,U,par) for U in (A,B)]
            if join(x,y,par)!=(L,D):continue
            u,v=pure(*x),pure(*y)
            if u and v:return ('par' if par else 'choice',u,v)
    return None


def interpret(t):
    if t[0]=='stop':return frozenset(['']),frozenset()
    if t[0]=='prefix':
        e=t[1]
        L,D=interpret(t[2])
        return frozenset(['']+[e+w for w in L]),frozenset((e+w,a,b) for w,a,b in D)
    return join(interpret(t[1]),interpret(t[2]),t[0]=='par')


def seq(L):
    branches=[('prefix',e,seq(frozenset(w[1:] for w in L if w.startswith(e))))
              for e in enabled(L,'')]
    if not branches:return ('stop',)
    node=branches[0]
    for v in branches[1:]:node=('choice',node,v)
    return node


def emit(t,csp=True):
    if t[0]=='stop':return 'STOP' if csp else 'delta'
    if t[0]=='prefix':return t[1]+(' -> ' if csp else ' . ')+emit(t[2],csp)
    op=((' ||| ' if csp else ' || ') if t[0]=='par' else (' [] ' if csp else ' + '))
    return '('+emit(t[1],csp)+op+emit(t[2],csp)+')'


def report(L,D):
    network,gap=flat(L,D)
    term=pure(L,D)
    if term:assert interpret(term)==(L,D)
    out={'marks':sorted(D),'pure_CSP':emit(term) if term else None,
         'pure_PA':emit(term,False) if term else None,'uncovered':gap}
    if network is not None:
        assert execute(L,network)==execute(L,network,True)==(L,D)
        out['incidence']=sum(map(len,network))
        out['CSP_leaves']={A:emit(seq(projection(L,A))) for A in network}
        out['PA_leaves_before_offer_renaming']={A:emit(seq(projection(L,A)),False) for A in network}
    return out


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('maximal',nargs='+',help='one character per occurrence identity')
    p.add_argument('--marks',help='JSON array of triples [history,a,b], default all future-preserving diamonds')
    args=p.parse_args()
    L=words(args.maximal)
    D=diamonds(L) if args.marks is None else frozenset(map(tuple,json.loads(args.marks)))
    print(json.dumps(report(L,D),indent=2))
