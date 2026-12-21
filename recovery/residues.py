"""Complete upper constructions for products of two X, Y and Z systems."""
from itertools import product

# Histories include both representatives of the marked final square.
DUAL={
 'X':{'':(0,1),'b':(2,3),'c':(2,3),'d':(2,3),'ca':(0,4),
      'cb':(4,3),'da':(0,4),'dac':(2,3),'cab':(2,4),'cba':(2,4)},
 'Y':{'':(0,1),'a':(2,3),'b':(2,3),'ab':(2,4),'ac':(4,1),
      'bc':(4,1),'abc':(4,3),'acb':(4,3),'bca':(0,3)},
 'Z':{'':(0,1),'b':(6,4),'d':(2,3),'da':(0,6),'db':(3,2),
      'dc':(4,5),'dbc':(5,4),'dab':(6,0),'dba':(6,0)}
}
SINGLE={
 'X':dict(zip(DUAL['X'],[0,1,1,1,0,2,0,1,1,1])),
 'Y':dict(zip(DUAL['Y'],[0,1,1,1,2,2,2,2,2])),
 'Z':dict(zip(DUAL['Z'],[0,1,2,0,3,1,0,1,1]))
}
MAX={'X':['b','dac','cab','cba'],'Y':['abc','acb','bca'],'Z':['b','dab','dba','dbc','dc']}
CONV={'X':['cab','cba'],'Y':['abc','acb'],'Z':['dab','dba']}
M={'X':2,'Y':2,'Z':3}


def check(kinds,root_set,versions):
    tables=[DUAL[k] if v else {w:(q,) for w,q in SINGLE[k].items()} for k,v in zip(kinds,versions)]
    seen=set()
    guards={}
    updates={}
    meet={}
    def run(row,r):return tuple(table[w][a] for table,w,a in zip(tables,row,r))
    for k,table in zip(kinds,tables):
        assert set(table)=={w[:i] for w in MAX[k] for i in range(len(w)+1)}
    for row in product(*tables):
        image=set()
        for r in root_set:
            q=run(row,r)
            image.add(q)
            cls=tuple(CONV[k][0] if w in CONV[k] else w for k,w in zip(kinds,row))
            assert meet.setdefault((cls,r),q)==q
            for i,(k,w,t) in enumerate(zip(kinds,row,tables)):
                for e in set('abc' if k=='Y' else 'abcd')-set(w):
                    view='' if k!='X' else dict(a='abcd',b='abcd',c='',d='a')[e]
                    key=q,i,e,frozenset(w).intersection(view)
                    assert guards.setdefault(key,w+e in t)==(w+e in t)
                    if w+e in t:
                        dest=run(row[:i]+(w+e,)+row[i+1:],r)
                        assert updates.setdefault((q,i,e),dest)==dest
        assert len(image)==len(root_set)
        seen.update(image)
    return len(seen)


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    for A,B in ('XX','XY','YY','XZ','YZ','ZZ'):
        m,n=M[A],M[B]
        k=A+B
        budgets=[]
        for count,flags,roots in [(1,(0,0),[(0,0)]),(2,(1,0),[(0,0),(1,0)]),
                 (3,(1,1),[(0,0),(0,1),(1,0)]),(4,(1,1),list(product(range(2),repeat=2)))]:
            v=check(k,roots,flags)
            budgets.append(v)
        assert budgets[:2]==[(m+1)*(n+1),(2*m+1)*(n+1)]
        assert budgets[-1]==(2*m+1)*(2*n+1)
        if n==2:assert budgets==[9,15,21,25]
        print(k,'block costs for 1,2,3,4 retained images',budgets)
    for l in range(1,1001):
        s=(l+1)//2
        f=2*l+s
        direct=2*f+(f+1)//2
        refined=2*f+2*s+(s+1)//2
        a,r=divmod(l,4)
        assert refined==25*a+[0,9,13,21][r]
        assert refined-direct==l%2
        if r==2:assert 2*(2*s+(s+1)//2)==f+1
    print('two-coordinate rounding identities l=1..1000')


if __name__=='__main__':verify()
