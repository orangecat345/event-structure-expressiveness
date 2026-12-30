"""Charts for a kernel relation and a disjoint collision relation.

Variable names are physical pairs even when several charts use them.
A collision must survive common actions and saturation by the kernel.
This relaxation need not realize a global code. Only UNSAT is used.
"""
import sys
from pathlib import Path
BASE = Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent))
from erase import (V,key,literal,down,need,combinations,product,dimacs,sat_tool,rup)
import tempfile,subprocess,hashlib,shutil,lzma,json
def obstacle(rotate=False,wide=False):
    need(type(rotate)is bool,'expected rotation flag')
    need(type(wide)is bool and (not wide or rotate),'wide mode requires symmetry')
    T=(0,1,3,7,8,9,11,15)if rotate else (0,1,2,4,8)
    keys=sorted(map(key,T))
    E=[(x,y) for x in V for y in V if x[3]<y[3] and sum(p>q for p,q in zip(x[:3],y[:3]))>=2]
    adj={x:set()for x in V}
    for x,y in E:
        adj[x].add(y);adj[y].add(x)
    ids={};out=[]
    def var(e=None):
        if e is None:e=-1-len(ids)
        elif rotate and type(e)is tuple:
            def rot(w):return (w&192)+((w>>2)&15)+((w&3)<<4)
            def move(t):return (*t[:-2],rot(t[-2]),rot(t[-1]))
            e=min(e,move(e),move(move(e)))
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
    def atleast(g,t):
        need(1<=t<=len(g),'bad threshold')
        # y_i,j means at least j of x_1..x_i true, one-sided implications
        A=[]
        for x in g:
            B=[var()for j in range(min(t,len(A)+1))]
            for j,v in enumerate(B):
                y=[A[j]] if j<len(A) else []
                add(-v,*y,x)
                if j:add(-v,*y,A[j-1])
            A=B
        return A
    def edge(x,y,k):
        need(x[3]<y[3],'orientation')
        return var(literal(x,y,k))
    def diag(x,y,k):
        return var(('d',*literal(x,y,k)))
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
        # Starting at 45 or 50 classes, impose a threshold for the number incident to diagonals.
        targets=(1,6,12,16,21,25,28,32,35) if wide else (1,9,16,22,28) if rotate else (1,9)
        gates=[var()for v in targets]
        for m in miss:
            atmost(m+[-u for u in gates],(8 if rotate else 3)+len(gates))
        for a,b in zip(gates,gates[1:]):add(-b,a)
        # Common action in a chart. Use same named survivor when counts agree,
        # switch that coordinate for a (1,2) or (2,1) overlap.
        for x,y in E:
            for i,(a,b) in enumerate(zip(x,y)):
                if a and b:
                    l=k if a==b else k[:i]+(3-k[i],)+k[i+1:]
                    add(-ee[x,y],edge(down(x,i),down(y,i),l))
        D={(x,y):diag(x,y,k) for x,y in E}
        D.update({(y,x):D[x,y]for x,y in E})
        for x,y in E:
            add(-D[x,y],-ee[x,y])
            for i,(a,b)in enumerate(zip(x,y)):
                if a and b:
                    l=k if a==b else k[:i]+(3-k[i],)+k[i+1:]
                    add(-D[x,y],diag(down(x,i),down(y,i),l))
        for y in V:
            for x,z in product(sorted(adj[y]),repeat=2):
                if x==z:continue
                if (x,z)in D:add(-ee[x,y],-D[y,z],D[x,z])
                else:add(-ee[x,y],-D[y,z])

        if not rotate:add(-gates[0],*(D[t] for t in E))
        leaders={}
        for x in V:
            if adj[x]:
                u=leaders[x]=var()
                for y in sorted(adj[x]):
                    if x[-1]>y[-1]:add(-u,-ee[x,y])
                add(-u,*(D[x,y]for y in sorted(adj[x])))
        if wide:limit=atleast(list(leaders.values()),targets[-1])
        for g,l in zip(gates,targets):
            if l==1:
                if rotate:add(-g,*(D[t] for t in E))
            elif wide:add(-g,limit[l-1])
            else:add(-g,atleast(list(leaders.values()),l)[l-1])
        if wide:
            Lo={y for x,y in E};Hi={x for x,y in E}
            sets=[set(V)-Lo,{x for x in V if x[-1]==1 or x not in Lo|Hi},set(V)-Hi]
            active={x:var() for x in V}
            for x in V:
                add(-active[x],*(D[x,y]for y in sorted(adj[x])))
                for y in sorted(adj[x]):add(-D[x,y],active[x])
            for G in sets:
                v=atleast([active[x] for x in sorted(G)if adj[x]],max(targets[j]-9-j for j in range(len(gates))))
                for j,g in enumerate(gates):
                    if targets[j]-9-j>0:add(-g,v[targets[j]-10-j])
    return ids,out,E


def binary(src,dst,nvars,stop):
    # LEAN Std.Tactic.BVDecide.LRAT.Parser.Binary, no negatives in RUP identifiers
    def signed(x):
        i=2*abs(x)+int(x<0)
        b=bytearray()
        while i>=128:
            b.append(128|(i&127))
            i>>=7
        b.append(i)
        return bytes(b)
    # contiguous id space. Table lookup avoids splitting every hint into digits twice.
    table=[signed(i)for i in range(-nvars,stop+1)]
    with src.open('rb')as f,dst.open('xb')as out:
        for line in f:
            out.write(b'a'+b''.join(table[k+nvars]for k in map(int,line.split())))
PROOFS={
    'ordinary':('dense46',15460,175530,519670,
           'b64a179663a924a3e04073b1c7032712aa99a4a8c0b9581581e6ab5684b067ec'),
    'compact':('rotate54',52284,347736,62123,
          '5159d3502515704f1d28d85a2f14db37bd0977751a0b8f88a552efe86eed3345'),
    'rotation':('rotate58',43852,340360,220715,
                '16171b530f20a106175ac72bdc6cb04a75be440abec49fc5866dbd1a52259c75')
}

def formula(rotate):
    name,nv,nc,steps,sha=PROOFS[rotate]
    ids,cnf,edges=obstacle(rotate!='ordinary',rotate=='rotation')
    data=dimacs(len(ids),cnf)
    need((len(ids),len(cnf),len(edges))==(nv,nc,567),'size')
    need(hashlib.sha256(data).hexdigest()==sha,'CNF changed')
    return data,cnf

def check(rotate):
    name,nv,nc,expected,sha=PROOFS[rotate]
    data,cnf=formula(rotate)
    with tempfile.TemporaryDirectory()as d:
        d=Path(d)
        stem=d/name
        src=d/'expanded.lrat'
        stem.with_suffix('.cnf').write_bytes(data)
        with lzma.open(BASE/(name+'.lrat.xz'),'rb')as f,src.open('wb')as out:
            shutil.copyfileobj(f,out,1<<20)
        print(name,'RUP text replay from frozen proof',file=sys.stderr,flush=True)
        steps=rup(cnf,src)
        need(steps==expected,'RUP length')
        print('Lean binary LRAT replay',file=sys.stderr,flush=True)
        packed=stem.with_suffix('.lrat')
        binary(src,packed,nv,nc+steps)
        r=subprocess.run([sat_tool('lean'),'--run',str(BASE.parent/'ChartLRAT.lean'),str(stem)],
                         cwd=d,capture_output=True,timeout=1200)
        ok=[s.split()for s in r.stdout.splitlines()if s.startswith(b'OK ')]
        need(not r.returncode and len(ok)==1 and int(ok[0][1])==len(cnf)and
             int(ok[0][2])==steps,'Lean LRAT '+(r.stdout+r.stderr).decode(errors='replace')[:800])
        return dict(cnf=sha,variables=nv,clauses=nc,steps=steps,lrat=src.stat().st_size,
                    binary=packed.stat().st_size,checked=['Python RUP text','Lean LRAT binary'])
if __name__=='__main__':print(json.dumps([check(k)for k in PROOFS],indent=2))
