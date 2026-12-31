"""Reconstruct the two pair tables independently, in (j,i) order."""
import subprocess,concurrent.futures
from enumerate36 import build,E,need
def cross(exe,data,jobs=3,s=56,reverse=False):
    n=len(data.splitlines())
    need(1<=jobs<=16 and n>0)
    def task(j):
        q=subprocess.run([str(exe),str(s),str(j),str(j+1)],input=data,capture_output=True,timeout=14400)
        need(not q.returncode and not q.stderr,q.stderr[-800:])
        return q.stdout.splitlines()
    order=range(n)if reverse else reversed(range(n))
    rows={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
        for t,block in enumerate(pool.map(task,order)):
            if t%30==0:print('pack'if reverse else'fill',t,'of',n,flush=True)
            for line in block:
                k,i,j=map(int,line.split()[:3])
                need(k==s and 0<=i<=j<n and(j,i)not in rows)
                rows[j,i]=line+b'\n'
    need(len(rows)==n*(n+1)//2)
    return b''.join(rows[k]for k in sorted(rows))
