"""Two copies of X with no joint U tag. Use --proof to replay the lower bound."""
import argparse
import hashlib
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile
from experiment import XWORDS, domains, guards, next_word, put, Experiment, ANCHORS

X13 = """
 0  1  1  3  4  5  3  5  5
 9 10 10 12 13 14 12 14 14
 9 10 10 12 13 14 12 14 14
 9 10 10 12 13 14 12 14 14
 4 37 37  5 40 41  5 41 41
 4 37 37  5 40 41  5 41 41
40 41 41 41 12 12 41 12 12
13 14 14 14  5  5 14  5  5
13 14 14 14  5  5 14  5  5
"""
ANCHOR=ANCHORS['X']
ROWS=list(domains('XX'))


def witness():
    table=dict(zip(ROWS,map(int,X13.split()),strict=True))
    guards('XX',table)
    test=Experiment('XX',table)
    tags=test.labels(frozenset())
    codes=set(table.values())
    actual={tuple(tags.get((i,q),'U') for i in range(2)) for q in codes}
    assert len(codes)==13 and actual==set(product(ANCHOR+('U',),repeat=2))-{('U','U')}
    print('XX no UU, 13 codes, 8 patterns, trials/hidden/paired',test.audit())
    return table


def count_classes(order,eq,k,clauses,nvar):
    """Every first occurrence must be flagged. Count flags by a unary counter."""
    seen=[]
    for i,x in enumerate(order):
        nvar+=1
        fresh=nvar
        clauses.append([fresh]+[eq(x,y) for y in order[:i]])
        now=list(range(nvar+1,nvar+k+1))
        nvar+=k
        clauses.append([-fresh,now[0]])
        for j,b in enumerate(seen):
            clauses.append([-b,now[j]])
            clauses.append([-b,-fresh]+([now[j+1]] if j+1<k else []))
        seen=now
    return nvar


def construct(path,k):
    rows=ROWS
    pairs={pair:i for i,pair in enumerate(combinations(rows,2),1)}
    number={h:i for i,h in enumerate(rows)}
    def eq(x,y):
        return pairs[x,y] if number[x]<number[y] else pairs[y,x]
    clauses=[]
    for x,y in pairs:
        u=eq(x,y)
        for i in range(2):
            for e in 'abcd':
                v,w=x[i],y[i]
                if e in v or e in w:continue
                a,b=next_word('X',v,e),next_word('X',w,e)
                if a is not None and b is not None:
                    t,z=put(x,i,a),put(y,i,b)
                    if t!=z:clauses.append([-u,eq(t,z)])
                elif a!=b and (e=='c' or (e=='d' and ('a' in v)==('a' in w))):
                    clauses.append([-u])
    for x,y,z in combinations(rows,3):
        a,b,c=eq(x,y),eq(y,z),eq(x,z)
        clauses.extend([[-a,-b,c],[-a,-c,b],[-b,-c,a]])
    anchor_rows=[y for y in rows if any(t in ANCHOR for t in y)]
    for x in rows:
        if x not in anchor_rows:
            clauses.append([eq(x,y) for y in anchor_rows])
    order=sorted(rows,key=lambda x:(sum(t not in ANCHOR for t in x),sum(map(len,x)),x))
    nvar=count_classes(order,eq,k,clauses,len(pairs))
    with path.open('w',encoding='ascii',newline='\n') as file:
        print('p cnf',nvar,len(clauses),file=file)
        for row in clauses:print(*row,0,file=file)
    print('K',k,'variables',nvar,'clauses',len(clauses),
          'sha256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    return pairs,number,eq,len(clauses)


def refute(path,exe,nclauses,timeout=600,seed=0):
    cmd=['cadical','-q','--lrat','--no-binary',f'--seed={seed}',str(path),'-']
    with subprocess.Popen(cmd,stdout=subprocess.PIPE) as solver:
        try:
            replay=subprocess.run([str(exe),str(path)],stdin=solver.stdout,
                                  stdout=subprocess.PIPE,encoding='ascii',timeout=timeout)
            solver.stdout.close()
            if replay.returncode or solver.wait(timeout=30)!=20:
                raise RuntimeError('No validated refutation')
        finally:
            if solver.poll() is None:
                solver.kill()
                solver.wait()
    if not replay.stdout.startswith(f'VERIFIED initial={nclauses} '):
        raise RuntimeError(replay.stdout)
    print(replay.stdout.strip(),flush=True)


def proof():
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'width3'))
    from proof import compile_checker,controls
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        exe=compile_checker(folder)
        controls(folder,exe)
        path=folder/'test.cnf'
        *_,size=construct(path,12)
        refute(path,exe,size)
        pairs,num,eq,_=construct(path,13)
        run=subprocess.run(['cadical','-q',str(path)],timeout=600,stdout=subprocess.PIPE,encoding='ascii')
        assert run.returncode==10
        model={int(i) for line in run.stdout.splitlines() if line.startswith('v ') for i in line.split()[1:]}
        t={x:min(num[y] for y in ROWS if y==x or eq(x,y) in model) for x in ROWS}
        assert all((t[x]==t[y])==(v in model) for (x,y),v in pairs.items())
        guards('XX',t)
        assert len(set(t.values()))==13
        tags=Experiment('XX',t).labels(frozenset())
        assert all((0,q) in tags or (1,q) in tags for q in t.values())
        print('SAT model independently decoded at K=13')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--proof',action='store_true')
    args=p.parse_args()
    witness()
    if args.proof:proof()
