"""Replay a fresh RUP-only text LRAT proof of the claimed square lower bound."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from square_search import make
from loose_search import make as loose

ROOT=Path(__file__).resolve().parent


def check(K=23,seed=0,kind='free',root=None,generate=False):
    with TemporaryDirectory() as d:
        path=Path(d)/'surplus.cnf'
        exe=Path(d)/'rup.exe'
        if kind=='free':f,_,_=loose(K)
        elif kind=='strict':f,_=make(K)
        elif kind=='two':f,_,_=loose(K,2,root=root)
        else:raise ValueError(kind)
        f.write(path)
        print(f'K={K} seed={seed} root={root} vars={f.n} clauses={len(f.clauses)} sha256={sha256(path.read_bytes()).hexdigest()}',flush=True)
        if generate:return
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT.parent/'width3'/'rup.cpp'),'-o',str(exe)],check=True)
        args=['cadical','-q','--lrat','--no-binary',f'--seed={seed}']
        if root is not None:args+=['-w',str(Path(d)/'witness')]
        args+=[str(path),'-']
        with subprocess.Popen(args,stdout=subprocess.PIPE) as solver:
            try:
                p=subprocess.run([str(exe),str(path)],stdin=solver.stdout,stdout=subprocess.PIPE,encoding='ascii',timeout=21600)
                solver.stdout.close()
                if p.returncode or solver.wait(timeout=30)!=20:raise RuntimeError('No verified refutation')
            finally:
                if solver.poll() is None:
                    solver.kill()
                    solver.wait()
        if not p.stdout.startswith(f'VERIFIED initial={len(f.clauses)} '):raise RuntimeError(p.stdout)
        print(p.stdout.strip())


if __name__=='__main__':
    if len(sys.argv)==1:check()
    elif sys.argv[1]=='--hashes':
        for c in (16,18,20,22):check(24,0,'two',c,True)
    else:
        r=int(sys.argv[4]) if len(sys.argv)>4 else None
        if r is not None and sys.argv[3]!='two':raise ValueError('Only width two has root splits')
        check(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],r)
