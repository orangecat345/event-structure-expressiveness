"""Check the witnesses and one-round commutations of the five existing models."""
from itertools import product
from math import factorial
from functools import lru_cache
import protocols as mod
from square import L,GLOBAL

def run(word,mode):
    q=0
    for e in word:
        if e=='a':q=int(q==2)
        elif e=='b':
            if mode=='wire':q=int('a' not in word[:word.index(e)])
            elif mode=='three':q=1+int(q==1)
            else:q=1
        else:q=1
    return q

def checks():
    for glob,words,alphabet in [(False,L,'abc'),(True,GLOBAL,'abcd')]:
        if glob:
            for h in words:
                if 'a' in h or 'b' in h:continue
                for t in words:
                    assert (h+'ab'+t in words)==(h+'ba'+t in words)
                if h+'a' in words and h+'b' in words:assert h+'ab' in words
        for mode in ('blind','wire','three'):
            G,U={},{}
            for h in words:
                q=run(h,mode)
                for e in set(alphabet)-set(h):
                    # The direct constructions work even with smaller views at a,b.
                    mask=dict(a='bc',b='d',c='',d='a')[e] if glob else ''
                    decision=h+e in words
                    assert G.setdefault((q,e,frozenset(h)&set(mask)),decision)==decision
                    if decision:
                        view=mode=='wire' and e=='b' and 'a' in h
                        assert U.setdefault((q,e,view),run(h+e,mode))==run(h+e,mode)
            assert (run('cab',mode)==run('cba',mode))==(mode!='blind')
        print('global' if glob else 'local','guard/update tables OK')
    for n in range(1,11):
        for r in range(n+1):
            outputs={tuple(run(h,'wire' if i<r else 'blind') for i,h in enumerate(t))
                     for t in product(['cab','cba'],repeat=n)}
            assert len(outputs)==2**(n-r)
    print('65 (n,r) constructions OK')

def protocols():
    for n in range(1,9):
        for name,g in mod.graphs(n).items():
            initial=next(iter(g))
            coll=name in ('WaitMerge','NatSplit')
            prefix='a' if name=='WaitMerge' else 'ack'
            sides={prefix+str(i) for i in range(n)} if coll else set()
            total=0
            for s,row in g.items():
                for a in sides & row.keys():
                    for b in sides & row.keys():
                        if a>=b:continue
                        assert g[row[a]][b]==g[row[b]][a]
                        total+=1
            @lru_cache(None)
            def paths(q):
                return sum(1 if x==initial else paths(x) for x in g[q].values())
            assert paths(initial)==(factorial(n) if coll else n)
            assert total==(n*(n-1)*2**n//8 if coll else 0)
            assert mod.count(g)==len(g)
            if n==8:print(name,'states',len(g),'words',paths(initial),'squares',total)
    print('40 protocol graphs checked')
if __name__=='__main__':
    checks()
    protocols()
