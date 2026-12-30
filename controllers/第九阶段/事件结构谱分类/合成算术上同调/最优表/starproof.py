"""Five charts suffice to force the entire optimal local covering.
The source alphabet has eight named returns. A chart chooses a surviving
identity independently for d,a,b,c; bit zero is d in this directory.
"""
from itertools import combinations,permutations,product
from collections import defaultdict,Counter
from pathlib import Path
import hashlib,json,lzma,sys,subprocess,tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(1,str(HERE.parent))
import erase,order
from returns import box,down,counted
from basis import need
STAR=(0,1,2,4,8)
def chart(r):
 v=box(r)
 e={(x,y)for x,y in combinations(v,2)
    if x[0]<y[0] and sum(a>b for a,b in zip(x[1:],y[1:]))>=2}
 t={(x,y,z)for x,y in e for z in v if (y,z)in e and (x,z)in e}
 C=[(x,) for x in v]+sorted(e)+sorted(t)
 hit=defaultdict(set)
 for j,B in enumerate(C):
  for k in range(1,len(B)+1):
   for U in combinations(B,k):hit[U].add(j)
 return v,e,t,C,hit


def problem(keys=STAR):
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
    cap=43
    allI={k:[var(('use',k,j))for j in range(len(C))]for k in keys}
    def count_to_three(t):
        A=[]
        for i,x in enumerate(t):
            if len(A)==3:add(-x,-A[-1])
            B=[var()for z in range(min(i+1,3))]
            add(-x,B[0])
            for j,y in enumerate(A):
                add(-y,B[j])
                if j+1<3:add(-x,-y,B[j+1])
            A=B
        return A
    def edge(ki,i):return ki^(1<<i)
    for ki,I in allI.items():
      for x in V:add(*(I[j] for j in sorted(hit[x,])))
      for l in (0,-1):
        opt=[];force=0
        for x in V:
            t=count_to_three([I[j]for j in sorted(hit[x,])if C[j][l]==x])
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
    for p in permutations(range(1,4)):
        z=[C.index(tuple(tuple(x[i]for i in (0,)+p)for x in g))for g in order.blocks(43)]
        add(*(-allI[0][k]for k in z))
    return ids,out,V,C


def negative():
    ids,out,_,_=problem()
    cnf=erase.dimacs(len(ids),out)
    with tempfile.TemporaryDirectory()as tmp:
        q=Path(tmp)/'star'
        q.with_suffix('.cnf').write_bytes(cnf)
        proof=q.with_suffix('.lrat')
        proof.write_bytes(lzma.decompress((HERE/'star43.lrat.xz').read_bytes()))
        steps=erase.rup(out,proof)
        r=subprocess.run([erase.sat_tool('lean'),'--run',str(HERE.parent/'ChartLRAT.lean'),str(q)],
                 cwd=tmp,capture_output=True,timeout=1200)
        ok=[s.split()for s in r.stdout.splitlines()if s.startswith(b'OK ')]
        need(r.returncode==0 and len(ok)==1 and int(ok[0][1])==len(out) and
             int(ok[0][2])==steps==47539,'Lean LRAT '+(r.stdout+r.stderr).decode(errors='replace')[:900])
    return dict(cnf=hashlib.sha256(cnf).hexdigest(),variables=len(ids),clauses=len(out),
                derived=steps,python_rup=True,lean_lrat=True)

def patterns():
    return sorted({tuple(sorted(tuple(tuple(x[i] for i in (0,)+p) for x in g)
             for g in order.blocks(43)))for p in permutations(range(1,4))})

def named(x,k):return order.named(x,tuple(1+((k>>j)&1)for j in range(4)))

def read_local(B,wrong=True):
    """Verify positive facets without auxiliary SAT variables or a solver."""
    result={}
    for k,t in B.items():
        need(0<=k<16 and len(t)==len(set(t))<=43 and t,'budget')
        need(set().union(*map(set,t))==set(order.V),'coverage')
        if not k and wrong:need(tuple(sorted(t))not in patterns(),'not a deviation')
        for g in t:
            need(len(g)>0 and len(set(g))==len(g),'empty or duplicate')
            for x,y in combinations(g,2):
                a,b=named(x,k),named(y,k)
                need(order.U[a&~b]==order.U[b&~a],'unallowed identification')
            for i in range(4):
                z={down(x,i)for x in g if x[i]}
                if not z:continue
                if len({p[i]for p in z})==1:need(any(z<=set(h)for h in t),'same-chart')
                l=k^(1<<i)
                if l in B:need(any(z<=set(h)for h in B[l]),'opposite-chart')
        for i in range(4):
            l=k^(1<<i)
            if l not in B:continue
            def common(t):
                return {u for g in t if (u:=tuple(x for x in g if x[i]!=1))}
            need(common(t)==common(B[l]),'different shared cuts')
        result[k]=len(t)
    return result

def positive():
    C=chart((2,2,2,2))[3]
    data=json.loads((HERE/'partial.json').read_bytes())
    facets={}
    for miss,t in data.items():
        R={int(k):[C[x]for x in g] for k,g in t.items()}
        need(set(R)==set(STAR)-{int(miss)},'facet')
        for p in permutations((1,2,3)):
            def perm(k):return sum(((k>>a)&1)<<b for b,a in enumerate((0,)+p))
            G={perm(k):[tuple(tuple(x[i]for i in (0,)+p)for x in g)for g in f]for k,f in R.items()}
            facets[perm(int(miss))]=read_local(G)
    need(set(facets)==set(STAR)-{0},'four facets')
    K={tuple(x for x in u) for k in range(4)for u in combinations(STAR[1:],k)}
    need(len(K)==15,'boundary of the tetrahedron')
    return dict(facets=facets,face_vector=[1,4,6,4],reduced_integer_cohomology={'2':'Z'})

def alignment():
    P=patterns();need(len(P)==3,'expected exactly three patterns')
    def restrict(t,i):return Counter(tuple(x for x in g if x[i]!=1)for g in t)
    tests=[]
    for j,g in enumerate(P):
        for i in range(4):
            f=restrict(g,i)
            match=[k for k,h in enumerate(P) if restrict(h,i)==f]
            need(match==[j],'chart-dependent pattern')
            need(all(not x or n==1 for x,n in f.items()),'ambiguous nonempty overlap')
            hidden=[h for h in g if all(x[i]==1 for x in h)]
            def compatible(h,k):
                return all(order.U[a&~b]==order.U[b&~a]for x in h for y in k
                           for a,b in [(named(x,0),named(y,1<<i))])
            solutions=[t for t in permutations(hidden) if all(compatible(u,v) for u,v in zip(hidden,t))]
            need(solutions==[tuple(hidden)],'swapping unseen colors')
            tests.append(dict(pattern=j,axis=i,unseen=len(hidden),match=match))
        # Counted moves are forced. Check every named occurrence separately.
        aut=counted(order.H,(2,)*4,g)
        phase=order.check_named(aut)
        need(len(phase['split'])==8,'width')
        for jx,h in enumerate(g):
            for i in range(4):
                z={down(x,i)for x in h if x[i]}
                if z:need(sum(z<=set(d)for d in g)==1,'alternative target')
        read_local({k:list(g) for k in range(16)},False)
    return dict(patterns=len(P),glue=tests,forced_named_moves=phase['edges'],split_count=len(phase['split']))

if __name__=='__main__':
    print(json.dumps(dict(mapping=alignment(),boundary=positive(),proof=negative()),indent=2))
