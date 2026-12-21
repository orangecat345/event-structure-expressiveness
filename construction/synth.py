"""Synthesize complete-code three-step controllers. Requires Python 3.10+ and CaDiCaL."""
import argparse
from collections import deque
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile
from shutil import which
from rup import check


def dist(x,y):
    return (x^y).bit_count()


def solve(kind,n,m,H,D,fixed=False,timeout=30):
    """Return a controller, None for UNSAT. A timeout raises and proves nothing."""
    assert kind in ('fifo','route') and min(n,m,H,D)>0
    if not __debug__:raise RuntimeError("Enable assertions")
    if H<3 or D<1: return None
    word=range(1<<m)
    labels=range(1+n+(1 if kind=='fifo' else n))
    unit=H==3 or D==1
    if len(labels)*(2 if unit else 1)>len(word): return None
    if unit and (fixed or m<n+1): return None
    if unit and kind=='route' and m==n+1 and 3*n>2**n: return None
    def wait(i): return n+1+(i if kind=='route' else 0)
    ids={}
    clauses=[]
    def var(*key):
        return ids.setdefault(key,len(ids)+1)
    masks=sorted((d.bit_count(),d) for d in word if 1<=d.bit_count()<=D)
    for x in word:
        for i,j in combinations(labels,2):
            clauses.append([-var(x,i),-var(x,j)])
    clauses.append([var(0,0)])
    if fixed:
        for i in labels:
            for x,y in combinations(word,2):
                clauses.append([-var(x,i),-var(y,i)])
    if unit:
        # Re-root in a recurrent component. Number bit axes along the first
        # n branches, then along one incoming W edge. Name that branch zero.
        for i in range(n):
            clauses.append([var(1<<i,i+1)])
        clauses.append([var(1<<n,wait(0))])
        # Keep only a closed recurrent component. Every retained state then
        # has at least one predecessor, even the idle word re-rooted at zero.
        for x in word:
            for j in labels:
                if j==0: prev=set(wait(i) for i in range(n))
                elif j<=n: prev={0}
                elif kind=='fifo': prev=set(range(1,n+1))
                else: prev={j-n}
                clauses.append([-var(x,j)]+[var(x^(1<<bit),i)
                                             for bit in range(m) for i in sorted(prev)])
            if m==n+1:
                for bit in range(m):
                    clauses.append([-var(x,0)]+[var(x^(1<<bit),i) for i in labels if i])
                for i in range(1,n+1):
                    for j,k in combinations(range(m),2):
                        clauses.append([-var(x,0),-var(x^(1<<j),i),-var(x^(1<<k),i)])
                    clauses.append([-var(x,0)]+[var(x^(1<<j)^(1<<k),wait(i-1))
                                                for j,k in combinations(range(m),2)])
                if kind=='route':
                    # In a terminal component every P and W has a successor.
                    near=[x^(1<<bit) for bit in range(m)]
                    for i in range(n):
                        clauses.append([-var(x,i+1)]+[var(y,wait(i)) for y in near])
                        clauses.append([-var(x,wait(i))]+[var(y,0) for y in near])
                    for y,z in combinations(near,2):
                        for i in range(n):
                            for j in range(n):
                                clauses.append([-var(x,0),-var(y,wait(i)),-var(z,wait(j))])
                    # The n endpoint idles have distinct sole incoming W labels.
                    # With all neighbours occupied, none can be one flip away.
                    sphere=[x^(1<<j)^(1<<k)^(1<<l) for j,k,l in combinations(range(m),3)]
                    # Unary counter: at least i of the first j are idle.
                    for j in range(len(sphere),0,-1):
                        for i in range(1,min(j,n)+1):
                            c=var('atleast',x,j,i)
                            rest=[var('atleast',x,j-1,i)] if i<j else []
                            clauses.append([-c,*rest,var(sphere[j-1],0)])
                            if i>1:
                                clauses.append([-c,*rest,var('atleast',x,j-1,i-1)])
                    if len(sphere)<n: return None
                    clauses.append([-var(x,0),var('atleast',x,len(sphere),n)])
    # good(x,j,b) is a witness for reaching an idle code in <= b flips.
    # Positive uses suffice. Arithmetic descends along P -> W -> idle.
    def good(x,j,b):
        if j==0: return var(x,0)
        if (x,j,b) in ids: return ids[x,j,b]
        a=var(x,j,b)
        clauses.append([-a,var(x,j)])
        t=wait(j-1) if j<=n else 0
        clauses.append([-a]+[good(x^d,t,b-k) for k,d in masks if k+(t!=0)<=b])
        return a
    for x in word:
        for i in range(n):
            clauses.append([-var(x,0)]+[good(x^d,i+1,H-k) for k,d in masks if k+2<=H])
    exe=which('cadical')
    if not exe: raise FileNotFoundError('Put CaDiCaL on PATH (included in Lean 4.34.1)')
    with tempfile.TemporaryDirectory() as folder:
        f=Path(folder)/'instance.cnf'
        with f.open('w',encoding='ascii') as out:
            print('p cnf',len(ids),len(clauses),file=out)
            for row in clauses: print(*row,0,file=out)
        proof=Path(folder)/'out.lrat'
        r=subprocess.run([exe,'-q','--lrat','--no-binary',str(f),str(proof)],stdout=subprocess.PIPE,
                         encoding='utf8',errors='replace',timeout=timeout)
        if r.returncode==20:
            count=check(clauses,proof)
            if kind=='route' and n==5 and m==6 and unit:
                import sys
                print('route 5 6 unit: RUP verified',len(ids),len(clauses),count,file=sys.stderr)
            return None
    if r.returncode!=10: raise RuntimeError(r.stdout[-300:])
    sat={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:]}
    assert all(any(a in sat for a in row) for row in clauses)
    code={x:i for x in word for i in labels if var(x,i) in sat}
    # Extract a deterministic suffix with minimum remaining distance.
    choices={}
    def next_step(x,j):
        if (x,j) in choices: return choices[x,j]
        if j==0: dest=0
        elif j<=n: dest=wait(j-1)
        else: dest=0
        costs=[]
        for k,d in masks:
            y=x^d
            if code.get(y)!=j: continue
            tail=0 if j==0 else next_step(y,dest)[0]
            costs.append((k+tail,y))
        choices[x,j]=min(costs,default=(10**9,-1))
        return choices[x,j]
    rows={}
    todo=deque([0])
    while todo:
        x=todo.popleft()
        if x in rows: continue
        j=code[x]
        targets=range(1,n+1) if j==0 else [wait(j-1) if j<=n else 0]
        out=[next_step(x,t)[1] for t in targets]
        assert -1 not in out
        rows[x]=[j,out]
        todo.extend(out)
    return dict(kind=kind,n=n,m=m,H=H,D=D,fixed=fixed,
                rows={str(x):rows[x] for x in sorted(rows)})


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=['fifo','route'])
    for arg in ['n','m','H','D']:p.add_argument(arg,type=int)
    p.add_argument('--fixed',action='store_true')
    p.add_argument('--timeout',type=int,default=30)
    args=p.parse_args()
    print(json.dumps(solve(**vars(args)),indent=2))
