"""Sufficient tests for both ordinary background limits. Single-letter event names."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import sys

BASE=Path(__file__).resolve().parent.parent
for folder in ('translation','construction'):
    sys.path.insert(0,str(BASE/folder))
from translate import alphabet,diamonds,words,validate
from models import populations


class Union:
    def __init__(self,seq):
        self.rep={s:s for s in seq}
    def find(self,x):
        if self.rep[x]!=x:self.rep[x]=self.find(self.rep[x])
        return self.rep[x]
    def join(self,x,y):
        a,b=sorted((self.find(x),self.find(y)))
        self.rep[b]=a


def data(L,D):
    validate(L,D)
    E=alphabet(L)
    order=sorted(L,key=lambda w:(len(w),w))
    future={x:frozenset(y[len(x):] for y in L if y.startswith(x)) for x in order}
    cl=Union(L)
    for w,a,b in D:
        for z in future[w+a+b]:cl.join(w+a+b+z,w+b+a+z)
    return E,order,future,{h:cl.find(h) for h in order}


def conflicts(L,D,guards,updates):
    """Sufficient inequalities across arbitrary starts of one controller."""
    E,order,future,cl=data(L,D)
    adj=set()
    def mark(x,y):
        assert cl[x]!=cl[y]
        adj.add((cl[x],cl[y]))
        adj.add((cl[y],cl[x]))
    for x,y in combinations(order,2):
        for e in set(E)-set(x+y):
            if not (set(x)^set(y))&set(guards[e]) and ((x+e in L)!=(y+e in L)):
                mark(x,y);break
    old=-1
    while old<len(adj):
        old=len(adj)
        for x,y in combinations(order,2):
            if (cl[x],cl[y]) in adj:continue
            for e in set(E)-set(x+y):
                if x+e in L and y+e in L and not (set(x)^set(y))&set(updates[e]) and (cl[x+e],cl[y+e]) in adj:
                    mark(x,y);break
    assert all((cl[x],cl[y]) in adj for x,y in combinations(order,2)
               if set(x)==set(y) and future[x]!=future[y])
    return adj


def tokens(L,D,updates,guards=None):
    """Quotient legal writes by possible key sharing and exchange transport."""
    E,order,future,cl=data(L,D)
    adj=conflicts(L,D,guards,updates) if guards is not None else set()
    tok=Union(w for w in order if w)
    for e in E:
        for x,y in combinations([w for w in order if w+e in L],2):
            if not (set(x)^set(y))&set(updates[e]) and (cl[x],cl[y]) not in adj:tok.join(x+e,y+e)
    for w,a,b in D:
        tok.join(w+a,w+b+a)
        tok.join(w+b,w+a+b)
    return {x:tok.find(x) for x in order if x}


def leaves(L,D,tok,residual=True):
    E,order,future,cl=data(L,D)
    avoid={frozenset((tok[w+a],tok[w+b])) for w,a,b in D}
    sig={}
    for w in order:
        symbols=[tok[w[:i+1]] for i in range(len(w))]
        assert len(set(symbols))==len(w)
        rel=frozenset((x,y) for x,y in combinations(symbols,2) if frozenset((x,y)) not in avoid)
        sig[w]=(frozenset(symbols),rel,future[w] if residual else None)
        assert sig[w]==sig[cl[w]]
    return [(x,y) for x,y in combinations(order,2) if cl[x]!=cl[y] and sig[x]==sig[y]]


def inspect(L,D):
    E=alphabet(L)
    blind={e:'' for e in E}
    full={e:E for e in E}
    plain={x:x[-1] for x in L if x}
    a=leaves(L,D,plain,False)
    b=leaves(L,D,plain)
    if not b:return [not a,True,True,True,True,True]
    c=leaves(L,D,tokens(L,D,blind,blind))
    d=leaves(L,D,tokens(L,D,full))
    e=leaves(L,D,tokens(L,D,full,blind))
    f=leaves(L,D,tokens(L,D,full,full))
    return [not a,not b,not c,not d,not e,not f]

W=words(['ab','ac','ba','bca','cab','cba'])
ROWS={1:['0121323303222'],
      2:['0341545222666','1223656505444'],
      3:['0771494939888','1394868222555','2553686818999'],
      4:['08b9444030888','1ca0575b8b444','2a6c7b7505bbb','3688959494000'],
      5:['05f3afa585ddd','1667bcbc0cfff','278dcbce3e555','3850dedf5faaa','4995eaeadaeee']}


def replay(L,D,rows,guards,updates):
    E,order,future,cl=data(L,D)
    G,U={},{}
    reached=defaultdict(set)
    for row in rows:
        assert len(row)==len(order)
        q={x:int(v,16) for x,v in zip(order,row)}
        for h,c in q.items():
            assert q[cl[h]]==c
            reached[h].add(c)
            for e in set(E)-set(h):
                yes=h+e in L
                assert G.setdefault((c,e,frozenset(h)&frozenset(guards[e])),yes)==yes
                if yes:
                    assert U.setdefault((c,e,frozenset(h)&frozenset(updates[e])),q[h+e])==q[h+e]
    assert all(len(v)==len(rows) for v in reached.values())
    return len(set().union(*reached.values()))


def check_rows():
    b={e:'' for e in 'abc'}
    for k,rows in ROWS.items():
        assert replay(W,diamonds(W),rows,b,b)==3*k+1
    D=diamonds(W)-{('','b','c')}
    assert replay(W,D,['0220111122211'],b,b)==3
    print('Three-letter W: retained starts 1..5, costs 4,7,10,13,16. Without the initial bc mark, cost 3.')


def subsets_of_marks(D):
    for n in range(len(D)+1):
        for s in combinations(sorted(D),n):yield frozenset(s)


def check_census():
    from storage import optimum
    from itertools import permutations
    families=populations()
    maximal={}
    count=Counter()
    other=Counter()
    exceptional=set()
    for L in families['Guarded']:
        D=diamonds(L)
        for s in subsets_of_marks(D):
            good=inspect(L,s)
            if s==D:maximal[L]=good
            count[tuple(int(v) for v in good)]+=1
            if good[1]:continue
            b={e:'' for e in 'abc'}
            K=optimum(L,s)[0]
            _,_,_,cl=data(L,s)
            adj=conflicts(L,s,b,b)
            if any(all((x,y) in adj for x,y in combinations(U,2))
                   for U in combinations(sorted(set(cl.values())),K)):
                other[K]+=1
            else:
                assert K==4
                exceptional.add((L,s))
    expected=set()
    for sigma in permutations('abc'):
        def rename(w):
            return ''.join(sigma['abc'.index(x)] for x in w)
        L=frozenset(map(rename,W))
        for extra in [{('','a','b')},{('c','a','b')}]:
            s=frozenset((rename(x),*sorted([rename(a),rename(b)])) for x,a,b in extra|{('','b','c')})
            expected.add((L,s))
    assert expected==exceptional and len(expected)==12
    assert count=={(1,1,1,1,1,1):1980,(0,1,1,1,1,1):108,
                   (0,0,0,1,1,1):278,(0,0,0,0,0,0):3}
    assert other=={1:53,2:36,3:180}
    for name in ['PES_live','BES','EBES','DES','grow','dynamic','CDES','Guarded']:
        print('Tag tests',name,[sum(maximal[L][i] for L in families[name]) for i in (0,1)],'of',len(families[name]))
    assert sum(v[0] for v in maximal.values())==949 and all(v[1] for v in maximal.values())
    print('All 2369 marked languages: 1980 plain, 108 residual, blind remainder',sorted(other.items()),'and W',len(exceptional))


def check():
    check_rows()
    check_census()


if __name__=='__main__':check()
