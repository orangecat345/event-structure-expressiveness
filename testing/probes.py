"""Strict-cost tests for finite marked occurrence languages. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json,sys,argparse

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'translation'))
from translate import alphabet,diamonds,words,validate,project
from storage import optimum

# '!' is a fresh occurrence of the tester. All public labels synchronize.
AUX='!'


def read_mark(marks,prefix,a,b,public):
    return a not in public or b not in public or (prefix,a,b) in marks


def sync(E,source,experiment):
    """Project completed histories to both participants. No hidden transition."""
    X,S=source
    Y,T=experiment
    L=frozenset(w for w in Y if project(w,E) in X)
    D=frozenset((w,a,b) for w,a,b in T if w in L and
                read_mark(S,project(w,E),a,b,E))
    validate(L,D)
    return L,D


def membership(w):
    assert w and AUX not in w
    return words([w+AUX]),frozenset()


def square(h,a,b):
    assert a<b and a not in h and b not in h and AUX not in h+a+b
    return (words([h+AUX+a+b,h+AUX+b+a,h+a+b+AUX]),
            frozenset([(h+AUX,a,b)]))


@lru_cache(None)
def cost(L,D):
    # Solve the whole compressed register problem. No probe formula used here.
    return optimum(L,D)[0]


def meter(E,source):
    validate(*source)
    assert AUX not in E and set(alphabet(source[0]))<=set(E)
    def ask(test):
        return cost(*sync(E,source,test))
    return ask


def recover(E,ask):
    """The decoder receives only the public alphabet and a scalar-cost oracle."""
    L={''}
    work=['']
    queries=Counter()
    while work:
        h=work.pop()
        for e in E:
            if e in h:continue
            v=h+e
            answer=ask(membership(v))
            queries['word']+=1
            if answer>len(v):
                L.add(v)
                work.append(v)
    D=set()
    for h,a,b in sorted(diamonds(L)):
        answer=ask(square(h,a,b))
        queries['square']+=1
        if answer>len(h)+2:D.add((h,a,b))
    return (frozenset(L),frozenset(D)),queries


def chain_codes(L):
    r=max(map(len,L))
    assert L==words([max(L,key=len)])
    return max(1,r)


def anchored(L,D):
    """A clique of disjoint guard answers and a strict coloring of the same size."""
    k,z=optimum(L,D)
    E=set(alphabet(L))
    def incompatible(x,y):
        return any((x+e in L)!=(y+e in L) for e in E-set(x+y))
    clique=next((rows for rows in combinations(sorted(L,key=lambda h:(len(h),h)),k)
        if all(incompatible(x,y) for x,y in combinations(rows,2))),None)
    return k,z,clique


def pointwise(E,source):
    """Check every legal prefix extension and every syntactically eligible square."""
    L,D=source
    for h in L:
        for e in E:
            if e in h:continue
            X,S=sync(E,source,membership(h+e))
            assert not S
            assert cost(X,S)==chain_codes(X)
            assert (cost(X,S)>len(h)+1)==(h+e in L)
    for h,a,b in diamonds(L):
        X,S=sync(E,source,square(h,a,b))
        assert X==square(h,a,b)[0]
        assert cost(X,S)==len(h)+2+int((h,a,b) in D)


def direct(expr,marks):
    assert all(w.isalnum() for w in expr)
    L=words(expr)
    D=diamonds(L) if marks is None else frozenset(map(tuple,json.loads(marks)))
    E=alphabet(L)
    log=[]
    query=meter(E,(L,D))
    def run(t):
        value=query(t)
        log.append(dict(maximal=sorted(w for w in t[0] if not any(w+e in t[0] for e in E+AUX)),
                        marks=sorted(t[1]),K=value))
        return value
    result,counts=recover(E,run)
    assert result==(L,D)
    return dict(alphabet=E,queries=counts,marks=sorted(result[1]),language=sorted(result[0]),log=log)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('maximal',nargs='+',help='one letter per event')
    p.add_argument('--marks',help='JSON triples [prefix,e,f], default all eligible diamonds')
    p.add_argument('--log',action='store_true')
    args=p.parse_args()
    data=direct(args.maximal,args.marks)
    if not args.log:del data['log']
    print(json.dumps(data,indent=2))
