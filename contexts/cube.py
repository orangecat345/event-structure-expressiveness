"""Boolean-cube refutations for collisions in independent powers.

The reduction is explained in cube.md. 'minimum' fixes the minimum size
of any chosen support. The extra singleton normalization only uses
coordinate and origin symmetries, not any result in smaller dimension.
"""
from itertools import combinations,product
from tempfile import TemporaryDirectory
from pathlib import Path
from hashlib import sha256
from square_search import Formula
import subprocess
import sys


def cube(n,minimum=1,second=None,side=None):
    if not 1<=minimum<=n//2:raise ValueError
    N=1<<n
    f=Formula()
    marks=[[f.var() for _ in range(n)] for _ in range(N)]
    for word in marks:
        for J in combinations(range(n),n+1-minimum):f.add(*(word[i] for i in J))
    for j in range(n):f.add(marks[0][j]*(1 if j<minimum else -1))
    for x,y in combinations(range(N),2):
        escape=[marks[v][s] for s in range(n) for v in (x,y) if not ((x^y)>>s)&1]
        for i in range(n):
            if ((x^y)>>i)&1:f.add(-marks[x][i],-marks[y][i],*escape)
    if second is not None:
        assert minimum==1 and 1<=second<n and side in (0,1)
        # Pick a singleton support minimizing the number of OTHER
        # directions marked at the vertex reached along that singleton.
        for i in range(n):
            f.add(marks[1][i]*(1 if (side if not i else i<=second) else -1))
        for x,i in product(range(N),range(n)):
            y=x^(1<<i)
            others=[j for j in range(n) if j!=i]
            for J in combinations(others,n-second):
                f.add(*(marks[x][j] for j in others),*(marks[y][j] for j in J))
    return f,marks


def check(n=4,k=1,t=None,s=None,seed=0,timeout=3600,generate=False):
    f,row=cube(n,k,t,s)
    with TemporaryDirectory() as d:
        path=Path(d)/'input.cnf'
        model=Path(d)/'model'
        f.write(path)
        print('cube',n,k,t,s,seed,f.n,len(f.clauses),sha256(path.read_bytes()).hexdigest(),flush=True)
        if generate:return
        exe=Path(d)/'rup.exe'
        rup=Path(__file__).resolve().parents[1]/'width3'/'rup.cpp'
        subprocess.run(['g++','-std=c++17','-O3',str(rup),'-o',str(exe)],check=True)
        cmd=['cadical','-q','--lrat','--no-binary',f'--seed={seed}','-w',str(model),str(path),'-']
        with subprocess.Popen(cmd,stdout=subprocess.PIPE) as p:
            try:
                a=subprocess.run([str(exe),str(path)],stdin=p.stdout,stdout=subprocess.PIPE,
                                 encoding='ascii',timeout=timeout)
                p.stdout.close()
                status=p.wait(timeout=35)
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()
        if status==20 and a.returncode==0 and a.stdout.startswith(f'VERIFIED initial={len(f.clauses)} '):
            print('cube',n,k,t,s,a.stdout.strip(),flush=True)
            return True
        if status==10:
            pos={int(i) for line in model.read_text().splitlines() if line.startswith('v ')
                 for i in line.split()[1:] if int(i)>0}
            sets=[sum(1<<i for i,v in enumerate(w) if v in pos) for w in row]
            assert min(m.bit_count() for m in sets)==k
            assert all(not (sets[x]&sets[y]) or ((sets[x]|sets[y])&~(x^y))
                       for x,y in combinations(range(1<<n),2))
            print('witness',n,sets,flush=True)
            return False
        raise RuntimeError((status,a.returncode,a.stdout[-160:]))


def all_proofs():
    import json
    from cube_check import hashes
    hashes()
    cases=json.loads(Path(__file__).with_name('cube_cases.json').read_text())
    for n,k,t,s,*_ in cases:
        if not check(n,k,t,s):raise RuntimeError('a claimed dimension has a counterexample')
    print('Replayed',len(cases),'refutations')


if __name__=='__main__':
    if sys.argv[1:]==['--proofs']:all_proofs()
    else:check(*map(int,sys.argv[1:]))
