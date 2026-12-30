"""Equivariance lower bounds for deterministic controllers.
Rotation of the three proper supports fixes the two names of each class.
Cover keys: d,a,b,c with bit 0 d. Equality keys: a,b,c,d with bit 0 a.
"""
from pathlib import Path
from collections import defaultdict
from itertools import combinations,product
import hashlib,lzma,json,sys,tempfile,subprocess
HERE=Path(__file__).resolve().parent
for p in (HERE.parent,HERE.parent/'最优表'):
    sys.path.insert(1,str(p))
import erase
from erase import V,key,literal,proj
from basis import need
from returns import down
from starproof import chart

def cover(cap=46,keys=(0,2),gen=(2,3,1)):
    V,E,T,C,hit=chart((2,2,2,2))
    ids={};out=[]
    def var(e=None):
        if e is None:e=-1-len(ids)
        return ids.setdefault(e,len(ids)+1)
    def add(*x):out.append(x)
    def atmost(g,m):
        if len(g)<=m:return
        if m==0:
            for a in g:add(-a)
            return
        if m==1 and len(g)<=6:
            for a,b in combinations(g,2):add(-a,-b)
            return
        A=[]
        for i,x in enumerate(g):
            if len(A)==m:add(-x,-A[-1])
            if i+1==len(g):break
            B=[var()for z in range(min(i+1,m))]
            add(-x,B[0])
            for j,y in enumerate(A):
                add(-y,B[j])
                if j+1<m:add(-y,-x,B[j+1])
            A=B

    # Two pass counts by least / greatest layer in each clique.
    top=cap-40
    allI={k:[var(('use',k,j))for j in range(len(C))]for k in keys}
    def local_counts(t):
        A=[]
        for i,x in enumerate(t):
            if len(A)==top:add(-x,-A[-1])
            B=[var()for z in range(min(i+1,top))]
            add(-x,B[0])
            for j,y in enumerate(A):
                add(-y,B[j])
                if j+1<top:add(-x,-y,B[j+1])
            A=B
        return A
    def edge(ki,i):return ki^(1<<i)
    for ki,I in allI.items():
      for x in V:
        L=[I[j]for j in sorted(hit[x,])]
        add(*L)
      for l in (0,-1):
        opt=[];force=0
        for x in V:
            t=local_counts([I[j]for j in sorted(hit[x,])if C[j][l]==x])
            if all(C[j][l]==x for j in hit[x,]):
                force+=1;t=t[1:]
            opt+=t
        need(force==41,'wrong number of compulsory endpoints')
        atmost(opt,cap-force)
      for j,g in enumerate(C):
        if len(g)<2:continue
        for i in range(4):
            U=tuple(down(x,i)for x in g if x[i]>0)
            if len(U)<=1:continue
            if len({x[i] for x in U})==1:add(-I[j],*(I[k]for k in sorted(hit[U])))
            if edge(ki,i) in allI:add(-I[j],*(allI[edge(ki,i)][k]for k in sorted(hit[U])))
      for l,J in allI.items():
       if ki==l:continue
       ds=[i for i in range(4)if (ki^l)>>i&1]
       if len(ds)>1:continue
       def sub(g):return tuple(x for x in g if all(x[i]!=1 for i in ds))
       D=defaultdict(list)
       for j,g in enumerate(C):D[sub(g)].append(j)
       for g,U in D.items():
        if not g:continue
        opts=U
        a=var();add(-a,*(J[j]for j in opts))
        for j in U:add(-I[j],a)

    index={g:j for j,g in enumerate(C)}
    p=(0,)+gen
    pi=[index[tuple(tuple(x[i]for i in p)for x in g)]for g in C]
    for k,I in allI.items():
        l=sum(((k>>a)&1)<<b for b,a in enumerate(p))
        if l in allI:
            J=allI[l]
            for j,t in enumerate(pi):
                if I[j]!=J[t]:add(-I[j],J[t])
    return ids,out,V,C

def partition(budget=49,T=(0,1,3),gen=(1,2,0)):
    need(41<=budget<=50 and 0<len(set(T))==len(T)and all(0<=i<16 for i in T),'scope')
    keys=sorted(map(key,T))
    E=[(x,y) for x in V for y in V if x[3]<y[3] and sum(p>q for p,q in zip(x[:3],y[:3]))>=2]
    adj={x:set()for x in V}
    for x,y in E:
        adj[x].add(y);adj[y].add(x)
    ids={};out=[]
    def var(e=None):
        if e is None:e=-1-len(ids)
        return ids.setdefault(e,len(ids)+1)
    def add(*x):out.append(x)
    def atmost(g,m):
        # Only forward implications for "at least j true literals so far".
        if len(g)<=m:return
        if m==0:
            for a in g:add(-a)
            return
        if m==1 and len(g)<=6:
            for a,b in combinations(g,2):add(-a,-b)
            return
        A=[]
        for i,x in enumerate(g):
            if len(A)==m:add(-x,-A[-1])
            if i+1==len(g):break
            B=[var()for z in range(min(i+1,m))]
            add(-x,B[0])
            for j,y in enumerate(A):
                add(-y,B[j])
                if j+1<m:add(-y,-x,B[j+1])
            A=B
    def edge(x,y,k):
        need(x[3]<y[3],'orientation')
        return var(literal(x,y,k))
    for k in keys:
        ee={(x,y):edge(x,y,k) for x,y in E}
        ee.update({(y,x):ee[x,y]for x,y in E})
        miss=[[],[]]
        for x in V:
            for j in range(3):
                atmost([ee[x,y] for y in sorted(adj[x])if y[3]==j],1)
            for orient in range(2):
                g=[ee[x,y] for y in sorted(adj[x]) if (x[3]>y[3])==bool(orient)]
                if g:
                    a=var()
                    add(*g,a)
                    miss[orient].append(a)
            # Complete triangles and forbidden wedges centered in layer zero.
            for y in sorted(adj[x]):
                if x[3]!=0 or y[3]!=1:continue
                for z in sorted(adj[x]):
                    if z[3]!=2:continue
                    a=ee[x,y];b=ee[x,z];c=ee.get((y,z))
                    if c:
                        add(-a,-b,c);add(-c,-a,b);add(-b,-c,a)
                    else:add(-a,-b)
        for y in V:
            for x,z in product(sorted(adj[y]),repeat=2):
                if x[3]>=z[3] or x in adj[z] or y[3]==0:continue
                add(-ee[x,y],-ee[y,z])
        for m in miss:
            need(len(m)==40,'rank count')
            atmost(m,budget-41)
        # Common action in a chart. Use same named survivor when counts agree,
        # switch that coordinate for a (1,2) or (2,1) overlap.
        for x,y in E:
            for i,(a,b) in enumerate(zip(x,y)):
                if a and b:
                    l=k if a==b else k[:i]+(3-k[i],)+k[i+1:]
                    add(-ee[x,y],edge(down(x,i),down(y,i),l))
    def shift(x):return sum(((x>>(2*i))&3)<<(2*j)for i,j in enumerate((*gen,3)))
    for u,i in ids.items():
        if type(u)is tuple:
            v=tuple(map(shift,u))
            if v in ids and v!=u:add(-i,ids[v])
    return ids,out


def trim(n,b):
    lines=[g for g in b.splitlines()if b' d 'not in g]
    need(lines[-1].split()[1]==b'0','expected empty clause')
    keep={n+len(lines)}
    for i in range(len(lines)-1,-1,-1):
        if n+1+i in keep:
            x,*xs=map(int,lines[i].split())
            need(x==n+1+i and xs[-1]==0,'nonconsecutive')
            keep.update(k for k in xs[xs.index(0)+1:-1] if k>n)
    idx={k:n+1+i for i,k in enumerate(sorted(keep))}
    res=[]
    for i in sorted(keep):
        _,*xs=map(int,lines[i-n-1].split())
        j=xs.index(0)+1
        t=[idx[i]]+xs[:j]+[idx.get(k,k)for k in xs[j:]]
        res.append(' '.join(map(str,t))+'\n')
    return ''.join(res).encode('ascii')

def no_alternative(e):
    from catalog import groups
    if not e:
        ids,out,_,C=cover(47,(0,1,2))
        out.append(tuple(-ids['use',0,C.index(g)]for g in groups(47)))
    else:
        ids,out=partition(50,(0,1,3,7,8))
        k=key(0)
        col={x[1:]+(x[0],):j for j,g in enumerate(groups(50))for x in g}
        E=[(x,y) for x in V for y in V if x[3]<y[3] and
           sum(p>q for p,q in zip(x[:3],y[:3]))>=2]
        out.append(tuple(ids[literal(x,y,k)]*(1 if col[x]!=col[y]else -1)for x,y in E))
    return ids,out

def check(e,generate=False,rigid=False):
    ids,clauses=no_alternative(e) if rigid else (partition() if e else cover()[:2])
    cnf=erase.dimacs(len(ids),clauses)
    name='partition49'if e else 'cover46'
    if rigid:name='only50'if e else 'only47'
    target=HERE/(name+'.lrat.xz')
    with tempfile.TemporaryDirectory()as tmp:
        q=Path(tmp)/name
        f=q.with_suffix('.cnf')
        l=q.with_suffix('.lrat')
        f.write_bytes(cnf)
        if generate:
            need(not target.exists(),'refuse to overwrite stored certificate')
            r=subprocess.run([erase.sat_tool('cadical'),'-q','--lrat','--no-binary',str(f),str(l)],
                             capture_output=True,timeout=300)
            need(r.returncode==20 and b'UNSATISFIABLE'in r.stdout,'no refutation')
            # Remove all additions outside the dependency cone of the empty clause.
            need(cnf==f.read_bytes(),'changed CNF')
            target.write_bytes(lzma.compress(trim(len(clauses),l.read_bytes()),preset=6))
        l.write_bytes(lzma.decompress(target.read_bytes()))
        n=erase.rup(clauses,l)
        print(name,len(ids),len(clauses),n,flush=True,file=sys.stderr)
        r=subprocess.run([erase.sat_tool('lean'),'--run',str(HERE.parent/'ChartLRAT.lean'),str(q)],
                         cwd=tmp,capture_output=True,timeout=600)
        ok=[s.split()for s in r.stdout.splitlines()if s.startswith(b'OK ')]
        need(not r.returncode and len(ok)==1 and int(ok[0][1])==len(clauses) and
             int(ok[0][2])==n>0,'Lean LRAT '+(r.stdout+r.stderr).decode(errors='replace')[:500])
        return dict(name=name,cnf=hashlib.sha256(cnf).hexdigest(),steps=n,variables=len(ids),
                    clauses=len(clauses),checked=['Python RUP','Lean LRAT'])
if __name__=='__main__':print(json.dumps([check(e,rigid=k)for e,k in product((False,True),repeat=2)],indent=2))
