"""Verify full X^2 counterexamples to injectivity and exact scale constants."""
from itertools import combinations,product
from fractions import Fraction as F
H=['','b','d','c','da','ca','cb','cab','dac']
def step(h,e):
    nxt=h+e
    if nxt=='cba':nxt='cab'
    return H.index(nxt) if nxt in H else None

def chart(tab):
    g,t={},{}
    for pair,z in tab.items():
        for j,e in product(range(2),'abcd'):
            h=H[pair[j]]
            if e in h:continue
            y=step(h,e)
            key=z,j,e,frozenset(h).intersection(dict(a='abcd',b='abcd',c='',d='a')[e])
            assert g.setdefault(key,y is not None)==(y is not None)
            if y is not None:
                a=list(pair)
                a[j]=y
                v=tab[tuple(a)]
                assert t.setdefault((z,j,e),v)==v
    return g,t

def irreducible(tab):
    g,t=chart(tab)
    for i,j in combinations(set(tab.values()),2):
        q={z:z for z in tab.values()}
        todo=[(i,j)]
        while todo:
            a,b=todo.pop()
            if q[a]==q[b]:continue
            s,r=q[a],q[b]
            q={z:r if y==s else y for z,y in q.items()}
            guard={}
            if any(guard.setdefault((q[z],*k),v)!=v for (z,*k),v in g.items()):break
            u={}
            for (z,*k),v in t.items():
                w=u.setdefault((q[z],*k),v)
                if q[v]!=q[w]:todo.append((v,w))
        else:return False
    return True

def expand(s):
    return {(i,j):s[(i if i<8 else 3)+8*(j if j<8 else 3)] for i,j in product(range(9),repeat=2)}


# Rows are the background. Last row and column (dac) copy the c index.
CASES = [
    ('ABBBEEEI CDDDGGGD CDDDGGGD CDDDGGGD FHHHJJJH FHHHJJJH FHHHJJJH IDDDGGGD',
     (10,4,3,3)),
    ('ABEBAKII CDGDCDDD CDGDCDDD CDGDCDDD FJHJFJJJ FJHJFJJJ FJHJFJJJ KIBIKIII',
     (11,4,4,3))
]


def verify():
    if not __debug__: raise RuntimeError('Enable assertions')
    for rows,expected in CASES:
        assert len(rows.split())==8 and all(len(s)==8 for s in rows.split())
        tab=expand(rows.replace(' ',''))
        assert irreducible(tab)
        sizes=(len(set(tab.values())),)+tuple(len({tab[i,j] for j in range(9)}) for i in (0,3,7))
        assert sizes==expected
        print('irreducible X^2 (K,E,C,F)',sizes,'pairs rejected',sizes[0]*(sizes[0]-1)//2)

    a,b=F(19897,20000), F(11166,20000)
    assert a**6 + b**6 <= 1 and 32*b**6 <= a**6
    rate=2*a+b
    assert rate==F(2548,1000)
    print('injective factor',rate,'8% loss factor',2*a+b*F(92,100))
    assert 2*a+b*F(92,100)>F(5,2)
    # Exact comparison of the log threshold with 76/1000 and 77/1000.
    for j in (76,77):
        assert ((rate/F(5,2))**1000 > (rate/(2*a))**j) == (j==76)
    print('critical average loss strictly between 76/1000 and 77/1000')


if __name__=='__main__':
    verify()
