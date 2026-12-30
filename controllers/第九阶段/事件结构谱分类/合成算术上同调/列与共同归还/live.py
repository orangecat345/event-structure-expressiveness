"""An external partial automaton attaining the integer column multiplier.
Inputs have promised domains. Commands outside a domain are never delivered.
Only the observations shown here are charged. No SAT or optimization package.
"""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
import json,sys,argparse
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent))
from basis import need
V=list(product(range(3),repeat=4))

def sources(tab=None):
    """Counts in (d,a,b,c) order. Proper types miss T3,T2,T1 respectively."""
    if tab is None:tab=json.loads((BASE/'two.json').read_bytes())
    need(len(tab)==2 and all(len(s)==81 and all(type(i)is int for i in s)for s in tab),'shape')
    need(set(tab[0]+tab[1])==set(range(88)),'wrong labels')
    return [dict(zip(V,s))for s in tab]

def sym(x):return x[0],x[2],x[1],x[3]

def window(x):
    return (7 if x[0]else 0)|(3 if x[1]else 0)|(5 if x[2]else 0)|(6 if x[3]else 0)
def down(x,i):return (*x[:i],x[i]-1,*x[i+1:])

def strip(F):
    hist=defaultdict(list);obs={};move={}
    for x in V:
        need(F[0][x]!=F[1][x],'repeated column')
        for t in range(2):
            c=F[t][x]
            hist[c].append((x,t))
            need(obs.setdefault(c,window(x))==window(x),'window clash')
            for i,n in enumerate(x):
                if n:
                    v=F[t][down(x,i)]
                    need(move.setdefault((c,i),v)==v,'column shift')
    R=defaultdict(set)
    for row in hist.values():
        for (x,t),(y,u)in combinations(sorted(row),2):
            h=y[0]-x[0]
            need(h in (1,2)and sum(r>s for r,s in zip(x[1:],y[1:]))>=2,'improper pair')
            R[t,u,h].add((x,y))
    for h in (1,2):
        need(not R[1,0,h]and R[0,1,h],'bridge direction')
        need(all((sym(x),sym(y))in R[0,0,h]for x,y in R[0,1,h]),'bridge inclusion')
    for x in V:
        if x[0]==2 and sum(i==2 for i in x[1:])>=2:
            need(all(len(hist[f[x]])==1 for f in F),'borrowed label')
    n=[len(set(f.values()))for f in F]
    need(n==[45,45]and len(hist)==88,'two columns')
    return dict(prices=n,labels=len(hist),cross=sorted(set(F[0].values())&set(F[1].values())),
        sizes=dict(Counter(map(len,hist.values()))),edges=len(move),
        intersections={'%d%d_%d'%k:sorted(S)for k,S in R.items()if k[0]!=k[1]and S},
        within=[[len(R[t,t,h])for h in(1,2)]for t in range(2)])

def physical(cyclic):
    """A separate expansion on all eight named bits, in a,b,c,d order."""
    D={};weights=(3,3,5,5,6,6,7,7)
    for y in range(256):
        s=0
        for i,k in enumerate(weights):
            if y>>i&1:s|=k
        for x in range(8 if cyclic else 1):
            if x&s:continue
            T=7^x^s
            A={4+i:(x,y^(1<<i))for i in range(8)if y>>i&1}
            if cyclic:
                for i in range(3):
                    if T>>i&1:A[i]=(x|(1<<i),y)
                if x==7:A[3]=(0,255)
            D[x,y]=((T,int(x==7)),A)
    return D

def represent(F,c,b,t):
    """Return palette index and phase height. Early T borrows two isolated rows."""
    x,y=c
    if x and not y:return 87+x+7*t,0
    q=tuple(((y>>(2*i))&3).bit_count()for i in (3,0,1,2))
    if x:
        h={4:1,2:2,1:3}[x]
        need(sum(q)==q[h]>0,'not a tower')
        q=tuple(q[h]-1 if i==h else 2 for i in range(4))
    return F[t][sym(q)if b else q],q[0]

def machine(p):
    """Column y=(output bit,strip index,phase). 15 command symbols for any p."""
    need(type(p)is int and p>=7,'modulus at least seven')
    D=list(product(range(2),range(2),range(p)))
    actions=[{(b,t,j):(b,t,(j+1)%p)for b,t,j in D}]
    for b,t in product(range(2),repeat=2):
        root=(b,t,0)
        step=(b^t,1-t,0)
        actions.append({root:step})
        A={(b,t,j):(b,t,j)for j in range(3,p-2)}
        A[root]=(1-b,0,0)
        actions.append(A)
    for b in range(2):
        root=(b,0,0)
        A={(b,1,j):(b,1,j)for j in range(p-2)}
        A[root]=(1-b,0,0)
        actions.append(A)
        for h in (1,2):
            u=(b,1,p-h)
            actions.append({root:(1-b,0,0),u:(1-b,0,p-h)})
    need(len(actions)==15,'alphabet')
    for start in D:
        R={start}
        z=len(R)-1
        while z<len(R):
            z=len(R);R|={a[x]for x in R for a in actions if x in a}
        need(len(R)==len(D),'unreachable')
    return D,actions

def congruence(p):
    """Attempt to identify each unordered pair, closing under all common inputs.
    Incomparable outputs are a checked contradiction. This tests E, not M."""
    D,A=machine(p)
    ds=Counter()
    for u,v in combinations(D,2):
        r={x:x for x in D}
        def join(x,y):
            i,j=r[x],r[y]
            if i==j:return False
            for z in D:
                if r[z]==j:r[z]=i
            return True
        join(u,v);rounds=0
        while all(t[0]==r[t][0]for t in D):
            step=False
            for a in A:
                temp={}
                for t,z in a.items():
                    if join(z,temp.setdefault(r[t],z)):step=True
            need(step,'nontrivial congruence')
            rounds+=1
        ds[rounds]+=1
    return dict(columns=len(D),commands=len(A),moves=sum(map(len,A)),pairs=sum(ds.values()),
                contradiction_rounds=dict(sorted(ds.items())))

def run(p=10,cyclic=True,F=None,environment=None,detail=False):
    if F is None:F=sources()
    X=physical(cyclic)
    D,A=machine(p) if environment is None else environment
    order=list(product(X,D))
    G=defaultdict(dict)
    for i,a in enumerate(A):
        for y,z in a.items():G[y][i+12]=z
    # Column actions are named 12..26. All first-coordinate moves use 0..11.
    def code(c,y):
        b,t,j=y
        a,k=represent(F,c,b,t)
        return b,a,(j+k)%p
    ids={}
    tab={}
    for k in order:
        ids[k]=tab.setdefault(code(*k),len(tab))
    obs={};nexts={};n=0;m=0
    for c,y in order:
        o,a=X[c];q=ids[c,y];value=o+(y[0],)
        need(obs.setdefault(q,value)==value,'readout')
        for i,u in a.items():
            v=ids[u,y]
            need(nexts.setdefault((q,i),v)==v,'same command on first factor')
            n+=1
        for i,z in G[y].items():
            v=ids[c,z]
            need(nexts.setdefault((q,i),v)==v,'same command on second factor')
            m+=1
    start=((0,0)if cyclic else(0,255),D[0])
    R={start};queue=[start]
    for c,y in queue:
        for target in [(u,y)for u in X[c][1].values()]+[(c,z)for z in G[y].values()]:
            if target not in R:R.add(target);queue.append(target)
    need(R==set(order),'unreached cut')
    k=51 if cyclic else 44
    total=k*len(D);separate=(k+1)*len(D)
    need(len(obs)==len(tab)==total and len(X)==(272 if cyclic else 256),'wrong number of codes')
    need(all(len({ids[c,y]for y in D})==len(D)for c in X),'lost columns')
    result=dict(modulus=p,first='C'if cyclic else 'A',second=len(D),initial=ids[start],
        physical=len(order),steps=[n,m],used_transitions=len(nexts),joint=total,separate=separate,
        bits=[(s-1).bit_length()for s in (total,separate)])
    if detail:
        result['table']=[dict(out=obs[s],next=[nexts.get((s,i))for i in range(27)])for s in range(total)]
    return result

def example(p=10,detail=False):
    return dict(columns=strip(sources()),external=congruence(p),
                window=run(p,False,detail=detail),cycle=run(p,True,detail=detail))

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--modulus',type=int,default=10)
    cli.add_argument('--detail',action='store_true',help='include every reachable code and used transition')
    a=cli.parse_args()
    print(json.dumps(example(a.modulus,a.detail),indent=2))
