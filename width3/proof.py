"""Generate the relaxed three-copy problem and stream a fresh RUP proof."""
from pathlib import Path
import argparse
import subprocess
import tempfile
import hashlib
import time

from cnf import construct

ROOT=Path(__file__).resolve().parent


def compile_checker(tmp):
    exe=tmp/'rup.exe'
    subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'rup.cpp'),'-o',str(exe)],check=True)
    return exe


def controls(tmp,exe):
    formula=tmp/'tiny.cnf'
    formula.write_bytes(b'p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n')
    good=b'5 -2 0 3 4 0\n6 1 0 5 1 0\n7 0 6 5 2 0\n'
    tests=[good, b's UNSATISFIABLE\n', good.split(b'7 0')[0],good.replace(b'6 5 2',b'6 5'),
           good.replace(b'3 4',b'3 3'),good.replace(b'3 4',b'5 4'),
           good.replace(b'3 4',b'-3 4'),b'4 d 3 0\n'+good]
    for i,data in enumerate(tests):
        run=subprocess.run([str(exe),str(formula)],input=data,capture_output=True,timeout=5)
        if run.returncode!=int(i!=0):raise RuntimeError((i,run))
    print('RUP checker controls: 1 accepted, 7 rejected')


def check(k,w,tmp,exe,timeout,seed=0):
    path=tmp/'width.cnf'
    c=construct(k,w,path)
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    print(f'K={k} W<={w} sha256={digest}',flush=True)
    args=['cadical','-q','--lrat','--no-binary',f'--seed={seed}',str(path),'-']
    start=time.monotonic()
    with subprocess.Popen(args,stdout=subprocess.PIPE) as solver:
        try:
            replay=subprocess.run([str(exe),str(path)],stdin=solver.stdout,
                                  stdout=subprocess.PIPE,encoding='ascii',timeout=timeout)
            solver.stdout.close()
            if replay.returncode:
                raise RuntimeError('No validated refutation')
            if solver.wait(timeout=30)!=20:
                raise RuntimeError('Expected solver exit 20')
        finally:
            if solver.poll() is None:
                solver.kill()
                solver.wait()
    if not replay.stdout.startswith(f'VERIFIED initial={c.size} '):
        raise RuntimeError(replay.stdout)
    print(replay.stdout.strip(),f'seconds={time.monotonic()-start:.2f}',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--point',nargs=2,type=int,metavar=('K','W'))
    p.add_argument('--timeout',type=int,default=10800)
    p.add_argument('--seed',type=int,default=0)
    arg=p.parse_args()
    if not __debug__:raise RuntimeError('Enable assertions')
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        exe=compile_checker(tmp)
        controls(tmp,exe)
        for k,w in ([arg.point] if arg.point else [(11,7),(17,3)]):
            check(k,w,tmp,exe,arg.timeout,arg.seed)
