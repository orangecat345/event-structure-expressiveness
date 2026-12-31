"""Independent extensions of the three-dimensional representatives to size
18 (Python method) and large slice enumeration (C++). Python 3.11+.
"""
import sys,os,tempfile,subprocess,platform,concurrent.futures
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement as profiles
H=Path(__file__).resolve().parent
K=H.parent
E=H/'evidence'
sys.path.insert(0,str(K))
import layers as L
from library import need,encode
def extend_roots():
    z={}
    b3=tuple(L.boxes(3))
    for p in profiles(range(1,8),4):
        if sum(p)!=18 or p[0]+p[1]<7:continue
        for t in L.normalized(p):
            m,n=L.canon3(t)
            if m not in z:
                need(m.bit_count()==18 and all(b&m for b in b3))
                z[m]=n
            else:need(z[m]==n)
    need(len(z)==13038 and sum(z.values())==1020327168)
    return (K/'evidence'/'representatives.txt').read_bytes()+''.join(f'{m:016x} {n}\n'for m,n in sorted(z.items())).encode('ascii')
def build(name,tmp):
    cxx=os.environ.get("CXX","g++")
    out=Path(tmp)/(name+('.exe'if os.name=='nt'else''))
    flags=['-std=c++14','-O3','-Wall','-Wextra','-fmax-errors=1']
    if os.name=='nt':flags.append('-static')
    if platform.machine().lower()in ('x86_64','amd64'):flags.append('-march=native')
    if name=='second' and os.name=='nt' and '-march=native'in flags:flags.append('-mno-avx512f')
    r=subprocess.run([cxx,*flags,str(H/(name+'.cpp')),'-o',str(out)],capture_output=True,timeout=300)
    need(not r.returncode and not r.stderr,r.stderr[-800:])
    return out
def sweep(exe,rows,tmp,jobs=3,lo=15,hi=18,budget=36):
    need(1<=jobs<=16)
    data=rows.splitlines(keepends=True)
    # Subprocesses work on disjoint batches. Order on disk is always root order.
    def batch(job):
        i,b=job
        target=Path(tmp)/('part_%05d.txt'%i)
        with target.open('wb')as out:
            r=subprocess.run([str(exe),str(lo),str(hi),str(budget)],input=b,stdout=out,stderr=subprocess.PIPE,timeout=14400)
        need(not r.returncode and not r.stderr,r.stderr[-800:])
        return target
    work=[]
    for i in range(0,len(data)):
        if i>=324 and (i-324)%40:continue
        j=i+1 if i<324 else i+40
        work.append((i,b''.join(data[i:j])))
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
        out=[]
        for k,t in enumerate(pool.map(batch,work)):
            if k%40==0:print('slice batches',k,'of',len(work),flush=True)
            out.append(t.read_bytes().replace(b'\r\n',b'\n'))
    return b''.join(out)
