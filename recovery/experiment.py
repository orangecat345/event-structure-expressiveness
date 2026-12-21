"""Exhaust the decoding experiment, including hidden labels and merge examples."""
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'spectrum'))
from slices import CASES,expand

XWORDS=['','b','d','c','da','ca','cb','cab','dac']
ZWORDS=['','b','d','da','db','dc','dab','dbc']
ANCHORS={'X':('','d'),'Z':('','dc','d')}
TARGET={'X':'cab','Z':'dab'}
LOCAL={'X':XWORDS,'Z':ZWORDS}
PRODUCT={'X':dict(zip(XWORDS,[0,1,1,1,0,0,2,1,1])),
         'Z':dict(zip(ZWORDS,[0,1,2,0,3,1,1,0]))}


def put(row,i,value):
    return row[:i]+(value,)+row[i+1:]


def next_word(kind,h,e):
    word=h+e
    if word==('cba' if kind=='X' else 'dba'):return TARGET[kind]
    if word in LOCAL[kind]:return word
    return None


def domains(kinds):
    return product(*(LOCAL[t] for t in kinds))


def guards(kinds,table):
    g,u={},{}
    for row in domains(kinds):
        q=table[row]
        for i,kind in enumerate(kinds):
            for e in 'abcd':
                h=row[i]
                if e in h:continue
                word=next_word(kind,h,e)
                view='' if kind=='Z' else dict(a='abcd',b='abcd',c='',d='a')[e]
                k=q,i,e,frozenset(h).intersection(view)
                assert g.setdefault(k,word is not None)==(word is not None),(row,k)
                if word is not None:
                    out=table[put(row,i,word)]
                    assert u.setdefault((q,i,e),out)==out,(row,q,i,e)
    return u


def closure(kinds,equalities):
    """Merge equal keys and close deterministic updates. Recheck all guards."""
    t={h:i for i,h in enumerate(domains(kinds))}
    pending=list(equalities)
    while pending:
        v,w=pending.pop()
        a,b=t[v],t[w]
        if a==b:continue
        for row in t:
            if t[row]==b:t[row]=a
        key={}
        for row in t:
            for i,k in enumerate(kinds):
                for e in 'abcd':
                    out=next_word(k,row[i],e)
                    if out is None:continue
                    dest=put(row,i,out)
                    prev=key.setdefault((t[row],i,e),dest)
                    if t[dest]!=t[prev]:pending.append((prev,dest))
    guards(kinds,t)
    return t


class Experiment:
    def __init__(self,kinds,table):
        self.kinds=kinds
        self.n=len(kinds)
        self.table=table
        self.delta=guards(kinds,table)
        self.slices={}

    def labels(self,fixed):
        if fixed in self.slices:return self.slices[fixed]
        sets=defaultdict(set)
        for row,q in self.table.items():
            if any(row[j]!=TARGET[self.kinds[j]] for j in fixed):continue
            for i,h in enumerate(row):
                if i not in fixed:sets[i,h].add(q)
        tags={}
        for i,t in enumerate(self.kinds):
            if i in fixed:continue
            for a in ANCHORS[t]:
                for q in sets[i,a]:
                    assert (i,q) not in tags
                    tags[i,q]=a
        self.slices[fixed]=tags
        return tags

    def run(self,order,labels,fixed=frozenset()):
        if not order:
            row=tuple(TARGET[t] if i in fixed else labels[i] for i,t in enumerate(self.kinds))
            return row,self.table[row],None
        i=order[0]
        row,child,_=self.run(order[1:],labels,fixed|{i})
        tags=self.labels(fixed)
        def at(h):return self.table[put(row,i,h)]
        if self.kinds[i]=='X':
            if (i,at('cb')) not in tags:w='cb'
            elif tags.get((i,at('ca')))=='d':w='c'
            else:w='ca'
        else:
            if tags.get((i,at('da')))!='':w='da'
            elif tags.get((i,at('db')))!='d':w='db'
            else:w='dab'
        q=at(w)
        assert (i,q) not in tags
        if self.kinds[i]=='X':
            a=self.delta.get((q,i,'a'))
            b=self.delta.get((q,i,'b'))
            other=self.delta.get((a,i,'b')) if tags.get((i,b))=='d' else b
            assert child in (a,other)
        else:
            is_db=any(self.table[s]==q and s[i]=='db' and all(
                s[j]==TARGET[self.kinds[j]] for j in fixed) for s in self.table)
            other=self.delta.get((q,i,'a')) if is_db else q
            assert child in (self.delta.get((q,i,'b')),other)
        return put(row,i,w),q,child

    def audit(self):
        tags=self.labels(frozenset())
        hidden=pair=trials=0
        for k in range(self.n+1):
            observed=Counter()
            post=defaultdict(set)
            decode={}
            for chosen in combinations(range(self.n),k):
                s=frozenset(chosen)
                for labels in product(*[('*',) if i in s else ANCHORS[t]
                                       for i,t in enumerate(self.kinds)]):
                    for order in permutations(chosen):
                        row,q,child=self.run(order,labels)
                        v=frozenset(i for i in range(self.n) if (i,q) not in tags)
                        assert v<=s and (not order or order[0] in v)
                        assert all(row[i]==labels[i]==tags[i,q] for i in range(self.n) if i not in s)
                        assert decode.setdefault((q,s-v),labels)==labels
                        observed[labels]+=1
                        if order:post[q,order[0]].add(child)
                        hidden+=int(s!=v)
                        trials+=1
            assert all(x==factorial(k) for x in observed.values())
            assert all(1<=len(t)<=2 for t in post.values())
            pair+=sum(len(t)==2 for t in post.values())
        return trials,hidden,pair


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    tests=[]
    for n in range(1,5):
        for j in range(n+1):
            kinds='X'*(n-j)+'Z'*j
            t={row:tuple(PRODUCT[k][h] for k,h in zip(kinds,row)) for row in domains(kinds)}
            tests.append(Experiment(kinds,t))
    for source,_ in CASES:
        raw=expand(source.replace(' ',''))
        tests.append(Experiment('XX',{(XWORDS[i],XWORDS[j]):q for (i,j),q in raw.items()}))
    small=closure('XX',[(('cb','cb'),('ca','d'))])
    big=closure('XXX',[(('cb','cb','d'),('ca','d','cb')),
                       (('cb','d','cb'),('d','d','cb'))])
    tests.extend([Experiment('XX',small),Experiment('XXX',big)])
    results=[test.audit() for test in tests]
    print('tables',len(tests),'label/order experiments',sum(r[0] for r in results))
    for test,counts in zip(tests[-2:],results[-2:]):
        print(test.kinds,'codes',len(set(test.table.values())),'trials/hidden/paired',counts)
    assert results[-2][1]>0 and results[-1][2]>0


if __name__=='__main__':verify()
