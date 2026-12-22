"""Canonical subdivisions of the width-two root-22 search.

Run only after roots 16, 18 and 20 have been excluded. See square.md.
"""
from itertools import product
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import json
from square_search import A,T,H
from loose_search import make


def lex(f,seq):
    """Enforce left >= right lexicographically on a list of bit pairs."""
    prev=[]
    for x,y in seq:
        if x==y:continue
        f.add(*prev,x,-y)
        u=f.var()
        f.add(*prev,-x,-y,u)
        f.add(*prev,x,y,u)
        prev=[-u]


def split(blocked,matched):
    if blocked not in (0,1) or matched not in (0,1):raise ValueError
    f,z,D=make(24,2,root=22)
    M=f.labels
    for p in range(2):
        if blocked:f.add(M[p,22,'a',0])
        else:
            for i in range(4):f.add(-M[p,22,'a',i])
    f.add(M[0,18,'a',2])
    if matched:f.add(M[0,19,'a',3])
    else:
        f.add(M[0,23,'a',3])
        f.add(-M[0,19,'a',3])
        f.add(-M[1,23,'a',3])
        for i in (0,1):f.add(-M[1,23,'a',i])
    for p,c in product(range(2),range(24)):
        for group,labels in (('a',A),('t',T)):
            for i,w in enumerate(labels):
                f.add(-M[p,c,group,i],*(z[(w,h) if p==0 else (h,w)][c] for h in H))
    for i in H[9:]:
        f.amo(z[0,i])
        f.amo(z[i,0])
    # Swap factors, independently swap blocked indices on the two
    # sides unless the root has fixed them. For a full matching, swap
    # free indices together. Compare on the one-sided anchor codes.
    def entry(p,i,c):
        return z[(i+1,0) if p==0 else (0,i+1)][c]
    for perm in permutations(blocked,matched):
        lex(f,((entry(p,i,c),entry(*perm(p,i,c))) for p,i,c in product(range(2),range(4),range(24))))
    return f,z,D


def permutations(blocked,matched):
    bits=range(2)
    for flip,l,r,s in product(bits,range(2-blocked),range(2-blocked),range(1+matched)):
        def ii(p,i):
            return i^((l,r)[p] if i<2 else s)
        def color(c):
            if c<16:
                i,j=ii(0,c//4),ii(1,c%4)
                return 4*j+i if flip else 4*i+j
            if c in (16,17):return (20 if flip else 16)+ii(1,c-16)
            if c in (20,21):return (16 if flip else 20)+ii(0,c-20)
            if c in (18,19):
                if matched:return c^s
                if c==19 and flip:return 23
            if c==23 and not matched and flip:return 19
            return c
        assert sorted(color(c) for c in range(24))==list(range(24))
        # Materialize the finite map before advancing the generator.
        table={(p,i,c):(p^flip,ii(p,i),color(c))
               for p,i,c in product(bits,range(4),range(24))}
        def perm(p,i,c,T0=table):
            return T0[p,i,c]
        yield perm

def check(b,m,seed=0,timeout=18000,generate=False):
    with TemporaryDirectory() as d:
        f,z,F=split(b,m)
        path=Path(d)/'input.cnf'
        model=Path(d)/'witness'
        f.write(path)
        print('case',b,m,'seed',seed,f.n,len(f.clauses),sha256(path.read_bytes()).hexdigest(),flush=True)
        if generate:return
        exe=Path(d)/'rup.exe'
        rup=Path(__file__).resolve().parents[1]/'width3'/'rup.cpp'
        subprocess.run(['g++','-std=c++17','-O3',str(rup),'-o',str(exe)],check=True)
        with subprocess.Popen(['cadical','-q','--lrat','--no-binary',f'--seed={seed}','-w',str(model),str(path),'-'],stdout=subprocess.PIPE) as solver:
            try:
                a=subprocess.run([str(exe),str(path)],stdin=solver.stdout,stdout=subprocess.PIPE,encoding='ascii',timeout=timeout)
                solver.stdout.close()
                status=solver.wait(timeout=45)
            finally:
                if solver.poll() is None:
                    solver.kill()
                    solver.wait()
        print('case',b,m,'status',status,a.returncode,a.stdout[-168:],flush=True)
        if status==20:
            if a.returncode or not a.stdout.startswith(f'VERIFIED initial={len(f.clauses)} '):
                raise RuntimeError('unverified')
        elif status==10:
            pos={int(i) for l in model.read_text().splitlines() if l.startswith('v ') for i in l.split()[1:] if int(i)>0}
            def pick(row):return next(c for c,v in enumerate(row) if v in pos)
            data=[pick(z[0,0]),[[[pick(F[side,e,c]) for c in range(24)] for e in range(8)] for side in range(2)]]
            path=Path(f'split24_{b}_{m}.json')
            path.write_text(json.dumps(data))
            import square_loose as sl
            print(sl.check_table(path))
        else:raise RuntimeError(status)


if __name__=='__main__':
    if sys.argv[1:]==['--hashes']:
        for b,m in product(range(2),repeat=2):check(b,m,generate=True)
    else:check(*map(int,sys.argv[1:]))
