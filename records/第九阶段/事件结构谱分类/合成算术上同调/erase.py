"""Chart constraints for order erasure. Dimensions a,b,c,d; bit 0 is a.
SAT witnesses are checked as local relations, not just Boolean assignments.
For UNSAT replay a pure RUP certificate and the Std Lean LRAT checker.
"""
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,lzma,os,shutil,subprocess
from basis import need
from order import blocks,U
from returns import box,down
HERE=Path(__file__).resolve().parent
V=box((2,)*4)
def key(i):return tuple(1+((i>>j)&1)for j in range(4))
def unkey(k):return sum((a-1)<<j for j,a in enumerate(k))
def proj(x,k):return sum((3 if v==2 else v*k[i])<<(2*i) for i,v in enumerate(x))
def literal(x,y,k):return proj(x,k),proj(y,k)
def readset(s):return tuple(int(a,16)for a in s)
def orbit(T,d):
    for p in permutations(range(3)):
        for r in range(1<<d):
            yield tuple(sorted(r^(x&8)^sum(((x>>i)&1)<<p[i]for i in range(3))for x in T))
def dimacs(n,out):
    return ('p cnf %d %d\n'%(n,len(out))+''.join(' '.join(map(str,g))+' 0\n' for g in out)).encode('ascii')

def problem(budget,T):
    need(41<=budget<=45 and 0<len(set(T))==len(T)and all(0<=i<16 for i in T),'scope')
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
    return ids,out

def semantic(budget,T,yes):
    """Positive side, implemented independently of the sequential counters."""
    prices=[]
    for i in T:
        k=key(i)
        A={proj(x,k) for x in V}
        R={x:{x}for x in A}
        for a,b in yes:
            if a not in A or b not in A:continue
            # Work in physical masks in order a,b,c,d. U is ordered d,a,b,c.
            def obs(x):return U[(x>>6)+4*(x&63)]
            need(obs(a&~b)==obs(b&~a) and (a>>6).bit_count()<(b>>6).bit_count(),
                 'incompatible pair')
            R[a].add(b);R[b].add(a)
            for j in range(4):
                common=a&b&(3<<(2*j))
                if common:
                    z=common if common.bit_count()==1 else (3-k[j])<<(2*j)
                    need((a^z,b^z)in yes,'broken descent')
        need(all(R[x]==R[y]for x in A for y in R[x]),'transitivity')
        price=len({frozenset(h)for h in R.values()})
        need(price<=budget,'over budget')
        prices.append(price)
    return prices

def from45(T):
    m={x[1:]+(x[0],):i for i,f in enumerate(blocks(45)) for x in f}
    def group(a):return m[tuple(((a>>(2*i))&3).bit_count() for i in range(4))]
    ids,_=problem(45,T)
    z={t for t in ids if isinstance(t,tuple) and group(t[0])==group(t[1])}
    return semantic(45,T,z)

def positive():
    cover={i:set()for i in range(41,46)}
    report={}
    data=json.loads((HERE/'local_witnesses.json').read_bytes())
    for label,codes in data.items():
        t,T=label.split('-')
        t=int(t);T=readset(T)
        need(len(codes)%4==0 and t in cover and len(T)==len(set(T)),'witness')
        yes={(int(codes[j:j+2],16),int(codes[j+2:j+4],16))for j in range(0,len(codes),4)}
        need(all(0<=a<256 and 0<=b<256 for a,b in yes),'unnamed')
        prices=semantic(t,T,yes)
        report[label]=dict(classes=prices,equalities=len(yes))
        # Transport by permuting the first three types and exchanging identities.
        for S in set(orbit(T,4)):
            for i in range(1,len(T)+1):
                cover[t].update(combinations(S,i))
    for i in range(41,45):
        if i>41:cover[i].update(cover[i-1])
    need(all(t in cover[44]for t in combinations(range(16),4)),'four charts')
    need(from45(range(16))==[45]*16,'45-state witness')
    return cover,report

NEG={41:('01','03'),42:('01','035'),43:('0124','0125','0127','0356'),
     44:('01234','01247','01256')}

def sat_tool(name):
    fb=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/(name+'.exe')
    tool=os.getenv(name.upper()) or (str(fb) if fb.exists() else shutil.which(name))
    need(tool,'set '+name.upper()+' to the executable path')
    return tool

def rup(cnf,path):
    """Replay RUP hints, with no access to the optimizer. Stale deleted clauses
    may safely be retained as consequences, but are never required to be true
    without a derivation. No non-RUP clause addition is accepted.
    """
    D=[None]+list(cnf)
    with path.open('rb')as f:
        for line in f:
            if b' d ' in line:continue
            i,*r=map(int,line.split())
            need(len(D)==i and r[-1]==0,'RUP identifier')
            j=r.index(0)
            cl=tuple(r[:j])
            true={-p for p in cl}
            need(not any(p in true for p in cl),'tautology')
            conflict=False
            for k in r[j+1:-1]:
                if not (0<k<i):raise ValueError('RUP hint')
                unit=0
                for p in D[k]:
                    if p in true:
                        unit=None;break
                    if -p not in true:
                        if unit and p!=unit:raise ValueError(('not unit',i,k))
                        unit=p
                if unit is None:continue
                if not unit:conflict=True;break
                true.add(unit)
            need(conflict,'no contradiction')
            D.append(cl)
            if not cl:return len(D)-1-len(cnf)
    raise ValueError('no empty clause')

def negatives(core=False,verbose=False):
    report={}
    with TemporaryDirectory() as tmp:
        params=[];expected=[]
        for t,sets in NEG.items():
            for s in sets:
                short=(t==44 and s=='01234')
                if core and not short:continue
                label=str(t)+'-'+s
                if verbose:print('RUP',label,flush=True)
                target=Path(tmp)/label
                cnf=target.with_suffix('.cnf')
                lrat=target.with_suffix('.lrat')
                ids,out=problem(t,readset(s))
                encoded=dimacs(len(ids),out)
                cnf.write_bytes(encoded)
                if short:lrat.write_bytes(lzma.decompress((HERE/'local_44.lrat.xz').read_bytes()))
                else:
                    r=subprocess.run([sat_tool('cadical'),'-q','--lrat','--no-binary',str(cnf),str(lrat)],
                                     capture_output=True,timeout=900)
                    need(r.returncode==20 and b'UNSATISFIABLE' in r.stdout,'generate refutation '+label)
                need(cnf.read_bytes()==encoded,'changed CNF')
                lines=rup(out,lrat)
                need(lines>0,'empty replay')
                report[label]=dict(variables=len(ids),clauses=len(out),sha256=hashlib.sha256(encoded).hexdigest(),
                                   rup=True,lean=True)
                if short:
                    need(lines==34664,'core proof length')
                    report[label]['steps']=lines
                params.append(str(target));expected.append(len(out))
        if verbose:print('Lean LRAT check',len(params),flush=True)
        r=subprocess.run([sat_tool('lean'),'--run',str(HERE/'ChartLRAT.lean'),*params],
                         cwd=tmp,capture_output=True,timeout=900)
        lines=[s.split() for s in r.stdout.splitlines() if s.startswith(b'OK ')]
        need(r.returncode==0 and [int(t[1])for t in lines]==expected and all(int(t[2])>0 for t in lines),
             'Lean LRAT '+(r.stdout+r.stderr).decode(errors='replace')[:900])
    return report

def rank(cols):
    basis={}
    for v in cols:
        while v:
            p=v.bit_length()-1
            if p not in basis:basis[p]=v;break
            v^=basis[p]
    return len(basis)

def homology(K):
    """Independent mod-2 cross-check. The integral calculation is in the notes."""
    size=[sum(len(t)==i for t in K)for i in range(1,9)]
    a=[1]
    for d in range(1,8):
        row={v:i for i,v in enumerate(sorted(u for u in K if len(u)==d))}
        a.append(rank(sum(1<<row[v] for v in combinations(t,d)) for t in K if len(t)==d+1))
    a.append(0)
    return dict(f=size,reduced=[n-a[i]-a[i+1]for i,n in enumerate(size)])

def filtration(verbose=False):
    yes,sat=positive()
    no=negatives(verbose=verbose)
    report={}
    cubes=set(t for n in range(1,9) for t in combinations(range(8),n))
    prev=set()
    for t in range(41,46):
        obstruction=set()
        for budget,seeds in NEG.items():
            if budget<t:continue
            for s in seeds:
                need(str(budget)+'-'+s in no,'missing proof')
                obstruction.update(orbit(readset(s),3))
        invalid={u for a in obstruction for u in cubes if set(a)<=set(u)}
        passed=yes[t]&cubes if t<45 else cubes
        need(not passed&invalid and passed|invalid==cubes and prev<=passed,'filtration gap')
        prev=passed
        report[t]=homology(passed)
        b={41:[3],42:[0,9],43:[0,0,23],44:[0,0,0,35],45:[]}[t]
        need(report[t]['reduced']==b+[0]*(8-len(b)),'Betti numbers')
    return dict(positive=sat,negative=no,slice=report,all_four=1820)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--core',action='store_true',help='stored refutation only, no optimizer')
    a=p.parse_args()
    if a.core:
        positive()
        print(negatives(True,True))
    else:print(filtration(True)['slice'])
