"""Search strict one-root colourings of the sequential surplus square."""
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

D=4
A=list(range(1,D+1))
T=list(range(D+1,2*D+1))
U={(i,j):2*D+1+t for t,(i,j) in enumerate((i,j) for i,j in product(range(D),repeat=2) if i!=j)}
H=list(range(1+2*D+len(U)))


def edges():
    for i in range(D):
        yield 0,i,A[i]
        yield 0,D+i,T[i]
    for (i,j),s in U.items():
        yield A[i],D+j,s


class Formula:
    def __init__(self):
        self.n=0
        self.clauses=[]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*lits):
        self.clauses.append(' '.join(map(str,(*lits,0))))
    def amo(self,l):
        for a,b in combinations(l,2):self.add(-a,-b)
    def write(self,path):
        path.write_bytes(('p cnf %d %d\n'%(self.n,len(self.clauses))+'\n'.join(self.clauses)+'\n').encode('ascii'))


def make(K):
    f=Formula()
    Y={}
    for axis,b in product(range(2),range(K)):
        for t in ['a','t']:
            vs=[]
            for i in range(D):
                v=f.var()
                Y[axis,b,t,i]=v
                vs.append(v)
            f.amo(vs)
    # Each column has a reserved code outside the joint grid, avoiding blocked rows.
    for axis in range(2):
        for i in range(D):
            if axis==0 and i>=2:continue
            c=16+i if axis==1 else 20+i
            f.add(Y[axis,c,'a',i])
            for j in range(2):f.add(-Y[1-axis,c,'a',j])
    if K==22:
        for i in (2,3):f.add(Y[0,16+i,'a',i])
    z={}
    B={}
    bits=(K-1).bit_length()
    for s in product(H,repeat=2):
        B[s]=[f.var() for j in range(bits)]
        allowed=list(range(K))
        if all(h in A for h in s):allowed=[(s[0]-1)*D+s[1]-1]
        z[s]={}
        for c in allowed:
            v=z[s][c]=f.var()
            for axis,h in enumerate(s):
                if h in A:f.add(-v,Y[axis,c,'a',h-1])
                elif h in T:f.add(-v,Y[axis,c,'t',h-1-D])
                elif h>2*D:
                    for i in range(2):f.add(-v,-Y[axis,c,'a',i])
            for j,b in enumerate(B[s]):f.add(-v,b if (c>>j)&1 else -b)
        f.add(*z[s].values())
        f.amo(z[s].values())
    outputs={}
    for axis in range(2):
        def pair(h,u):return (h,u) if axis==0 else (u,h)
        for x,e,y in edges():
            for other in H:
                s=pair(x,other)
                t=pair(y,other)
                for c,v in z[s].items():
                    key=axis,e,c
                    if key not in outputs:outputs[key]=[f.var() for _ in range(bits)]
                    for b1,b2 in zip(B[t],outputs[key]):
                        f.add(-v,-b1,b2)
                        f.add(-v,b1,-b2)
    if K==24:
        # Under the 24-code hypothesis a double collision would cost nine slots
        # among eight jointly unblocked codes. One-axis collisions cost 5*5.
        for c in range(16):f.add(-z[0,0][c])
        special=[(0,0)]+[(i,0) for i in A]+[(0,i) for i in A]
        for c in range(K):f.amo([z[s][c] for s in special])
        f.add(*(z[0,0][c] for c in (16,18,20,22)))
        for axis in range(2):
            for i in (2,3):
                reserve=[]
                for c in range(16,K):
                    v=f.var()
                    reserve.append(v)
                    f.add(-v,Y[axis,c,'a',i])
                    for h in range(2):f.add(-v,-Y[1-axis,c,'a',h])
                f.add(*reserve)
        # If the input of a blind action is shared with A_i, its image
        # for j != i must be disjoint from both blocked anchors.
        for axis in range(2):
            def node(h,y):return (h,y) if axis==0 else (y,h)
            for y in H:
                for j in range(4):
                    avoid=f.var()
                    for c,v in z[node(T[j],y)].items():
                        for h in range(2):f.add(-avoid,-v,-Y[axis,c,'a',h])
                    for c,v in z[node(0,y)].items():
                        for i in range(4):
                            if i!=j:f.add(avoid,-v,-Y[axis,c,'a',i])
    return f,z


def solve(K,timeout):
    f,z=make(K)
    print('K',K,'vars',f.n,'clauses',len(f.clauses),flush=True)
    with TemporaryDirectory() as d:
        path=Path(d)/'x.cnf'
        f.write(path)
        result=subprocess.run(['cadical','-q',str(path)],capture_output=True,encoding='ascii',timeout=timeout)
    print('status',result.returncode,result.stdout[:50],result.stderr[:150],flush=True)
    if result.returncode==10:
        pos={int(i) for l in result.stdout.splitlines() if l.startswith('v ') for i in l.split()[1:] if int(i)>0}
        rows=[[next(c for c,v in z[h,g].items() if v in pos) for g in H] for h in H]
        Path('square'+str(K)+'.json').write_text(json.dumps(rows))
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
