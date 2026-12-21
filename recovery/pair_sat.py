"""Check the two-root slice obstructions by direct equivalence constraints."""
from pathlib import Path
from itertools import product, combinations
import tempfile
import sys
import hashlib
from pattern import refute,count_classes

WORDS={'X':['','b','d','c','da','ca','cb','cab'],
       'Z':['','b','d','da','db','dc','dab','dbc']}


def obligations(k,h,e):
    if e in h:return None,None,None
    v=h+e
    if v=='cba' and k=='X':v='cab'
    if v=='dba' and k=='Z':v='dab'
    view='' if k=='Z' else dict(a='abcd',b='abcd',c='',d='a')[e]
    return frozenset(h).intersection(view),v in WORDS[k] or (k=='X' and v=='dac'),v if v in WORDS[k] else None


def construct(path,kinds,root_count=2,limits=None):
    axes=[WORDS[k] for k in kinds]
    rows=list(product(range(root_count),*axes))
    ids={v:i for i,v in enumerate(rows)}
    edges={p:i for i,p in enumerate(combinations(rows,2),1)}
    def eq(x,y):return edges[x,y] if ids[x]<ids[y] else edges[y,x]
    clauses=set()
    def add(*clause):clauses.add(tuple(sorted(set(clause))))
    for x,y in edges:
        t=eq(x,y)
        if x[1:]==y[1:] and root_count==2:add(-t)
        for i,k in enumerate(kinds,1):
            for e in 'abcd':
                vx,px,nx=obligations(k,x[i],e)
                vy,py,ny=obligations(k,y[i],e)
                if vx is None or vy is None:continue
                if vx==vy and px!=py:add(-t)
                if nx and ny:
                    a=x[:i]+(nx,)+x[i+1:]
                    b=y[:i]+(ny,)+y[i+1:]
                    if a!=b:add(-t,eq(a,b))
    if root_count>2:
        for h in product(*axes):
            add(*[-eq((0,)+h,(r,)+h) for r in range(1,root_count)])
    clauses=list(sorted(clauses))
    nvar=len(edges)
    for i,k in enumerate(kinds,1):
        # First k varies, the other coordinate is frozen at h.
        for h,bound in (limits[i-1] if limits else [('',6 if k=='X' else 8),('d',5 if k=='X' else 7)]):
            order=[x for x in rows if x[3-i]==h]
            order.sort(key=lambda x:(axes[i-1].index(x[i]),x[0]))
            nvar=count_classes(order,eq,bound,clauses,nvar)
    with path.open('w',encoding='ascii',newline='\n') as file:
        total=len(clauses)+len(rows)*(len(rows)-1)*(len(rows)-2)//2
        print('p cnf',nvar,total,file=file)
        for z in clauses:print(*z,0,file=file)
        for x,y,z in combinations(rows,3):
            a,b,c=eq(x,y),eq(y,z),eq(x,z)
            file.write(f'{-a} {-b} {c} 0\n{-a} {-c} {b} 0\n{-b} {-c} {a} 0\n')
    print(kinds,root_count,'roots',nvar,'variables',total,'clauses sha256',
          hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    return total


CASES=[('XX',None),('XZ',None),('ZZ',([('',9),('d',8),('dc',7)],)*2)]


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'width3'))
    from proof import compile_checker,controls
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        exe=compile_checker(folder)
        controls(folder,exe)
        path=folder/'test.cnf'
        for t,limits in CASES:
            n=construct(path,t,limits=limits)
            refute(path,exe,n,timeout=1800)


if __name__=='__main__':main()
