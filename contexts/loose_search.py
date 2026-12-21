"""Optional search for a two-component controller, independently replayed by square_loose.py."""
from square_search import A,T,H,U,Formula,edges
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import json,subprocess,sys


def make(K,width=0,seed=None):
    f=Formula()
    cols=range(K)
    states=H if width else range(10)
    M={}
    z={}
    for side,c in product(range(2),cols):
        for t in ['a','t']:
            vs=[]
            for i in range(4):
                y=f.var()
                M[side,c,t,i]=y
                vs.append(y)
            f.amo(vs)
    # A label is mandatory outside the 4 x 4 base cells in each slice.
    for side,i in product(range(2),range(4)):
        if side==0 and i>=2:continue
        c=16+i if side==1 else 20+i
        f.add(M[side,c,'a',i])
        for j in range(2):f.add(-M[1-side,c,'a',j])
    if K==22:
        for i in (2,3):f.add(M[0,16+i,'a',i])
    elif K>22:
        for i in (2,3):
            vs=[]
            for c in range(16,K):
                t=f.var()
                vs.append(t)
                f.add(-t,M[0,c,'a',i])
                for j in (0,1):f.add(-t,-M[1,c,'a',j])
            f.add(*vs)
    for s in product(states,repeat=2):
        z[s]=[f.var() for c in cols]
        f.add(*z[s])
        if s[0] in A and s[1] in A:f.add(z[s][4*(s[0]-1)+s[1]-1])
        if not all(s) and max(s)<9:f.amo(z[s])
        if seed and max(s)<9:
            f.add(z[s][seed[s[0]][s[1]]])
            f.amo(z[s])
        if width and all(s):
            if width==1:f.amo(z[s])
            else:
                prev=[]
                for v in z[s]:
                    curr=[f.var() for _ in range(width)]
                    for j,u in enumerate(prev):
                        f.add(-u,curr[j])
                        if j+1<width:f.add(-u,-v,curr[j+1])
                        else:f.add(-u,-v)
                    f.add(-v,curr[0])
                    prev=curr
        for c,v in enumerate(z[s]):
            for side,i in enumerate(s):
                if i in A:f.add(-v,M[side,c,'a',i-1])
                if i in T:f.add(-v,M[side,c,'t',i-5])
                if i>=9:
                    for j in range(2):f.add(-v,-M[side,c,'a',j])
    D={}
    for side,e,c in product(range(2),range(8),cols):
        F=D[side,e,c]=[f.var() for d in cols]
        f.add(*F)
        for i,a,j in edges():
            if e!=a:continue
            if not width:j=min(9,j)
            for t in states:
                s=(i,t) if side==0 else (t,i)
                u=(j,t) if side==0 else (t,j)
                for v,w in zip(F,z[u]):f.add(-z[s][c],-v,w)
    return f,z,D


def solve(K,width,timeout,seed=None):
    f,z,D=make(K,width,seed)
    print('K',K,'width',width,'vars',f.n,'clauses',len(f.clauses),flush=True)
    with TemporaryDirectory() as d:
        path=Path(d)/'x.cnf'
        f.write(path)
        result=subprocess.run(['cadical','-q',str(path)],capture_output=True,encoding='ascii',timeout=timeout)
    print('status',result.returncode,flush=True)
    if result.returncode==10:
        pos={int(i) for l in result.stdout.splitlines() if l.startswith('v ') for i in l.split()[1:] if int(i)>0}
        def pick(row):return next(c for c,v in enumerate(row) if v in pos)
        data=[pick(z[0,0]),[[[pick(D[side,e,c]) for c in range(K)] for e in range(8)] for side in range(2)]]
        path=Path('loose%d_%d%s.json'%(K,width,'s' if seed else ''))
        path.write_text(json.dumps(data))
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
