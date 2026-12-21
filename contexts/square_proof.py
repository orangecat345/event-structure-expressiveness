"""Replay a fresh RUP-only text LRAT proof of the claimed square lower bound."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from square_search import make
from loose_search import make as loose

ROOT=Path(__file__).resolve().parent


def check(K=23,seed=0,kind='free'):
    with TemporaryDirectory() as d:
        path=Path(d)/'surplus.cnf'
        exe=Path(d)/'rup.exe'
        if kind=='free':f,_,_=loose(K)
        elif kind=='strict':f,_=make(K)
        elif kind=='two':f,_,_=loose(K,2)
        else:raise ValueError(kind)
        f.write(path)
        print(f'K={K} seed={seed} vars={f.n} clauses={len(f.clauses)} sha256={sha256(path.read_bytes()).hexdigest()}',flush=True)
        subprocess.run(['g++','-std=c++17','-O3',str(ROOT.parent/'width3'/'rup.cpp'),'-o',str(exe)],check=True)
        args=['cadical','-q','--lrat','--no-binary',f'--seed={seed}',str(path),'-']
        with subprocess.Popen(args,stdout=subprocess.PIPE) as solver:
            try:
                p=subprocess.run([str(exe),str(path)],stdin=solver.stdout,stdout=subprocess.PIPE,encoding='ascii',timeout=7200)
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
    else:check(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
