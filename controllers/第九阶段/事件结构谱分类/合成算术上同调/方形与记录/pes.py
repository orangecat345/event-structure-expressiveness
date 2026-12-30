"""Explicit prime event structure and configuration replay.
No synthetic observer state is used in the conflict and concurrency test.
For large depths the ordinary tree is exponential. Use square.py for the formula.
"""
import json,argparse
from itertools import combinations,product
from square import table,label,steps,coarse,need
def generate(k,p,L):
    table(k,p)
    need(type(L)is int and L>=0,'ordinary depth bound')
    root=-1
    parents=[];labels=[];visible=[];children={root:[]}
    forks={}
    def edge(e,a,b=1):
        j=len(parents)
        parents.append(e);labels.append(a);visible.append(int(b))
        children[e].append(j);children[j]=[]
        return j
    def probe(e,t):
        for i in range(t,-1,-1):e=edge(e,'P',i>0)
    def arm(e,t):
        stack=[(e,t,0,0)]
        while stack:
            x,j,r,s=stack.pop()
            probe(x,j)
            if r<p-1:stack.append((edge(x,'R'),(j+1)%p,r+1,s))
            if not s:stack.append((edge(x,'S'),0,r,1))
    def fork(e):
        R=[];v=e
        for i in range(1,p):
            v=edge(v,'R');R.append(v)
        S=edge(e,'S')
        forks[e]=(R,S)
    jobs=[(root,0,0)]
    for e,z,l in jobs:
        if z==k:fork(e)
        if z>k:arm(e,z-k-1)
        if l==L:continue
        for a in 'NG':
            if a=='N':
                x=(z+1)%k if z<k else k if z==k else k+1+(z-k)%p
            else:x=(k if not z else k+1)if z<k else int(z!=k)
            jobs.append((edge(e,a,x>=k),x,l+1))
    free={(R[0],S)for R,S in forks.values()}
    conflicts=[(i,j)for A in children.values()for i,j in combinations(A,2)if(i,j)not in free]
    return dict(k=k,p=p,depth=L,parent=parents,label=labels,output=visible,
                conflict_seeds=conflicts,forks=list(forks.values()))

def graph(P):
    """Rebuild from the forest, local conflict seeds and output marks only.
    Keys are maximal events, so the same unordered ideal is visited once."""
    k,p=P['k'],P['p']
    A=P['parent'];B=P['label'];O=P['output']
    C={-1:[]};Z={-1:0};F=set(map(tuple,P['conflict_seeds']))
    need(len(B)==len(A)==len(O),'marks')
    for i,v in enumerate(A):
        need(v in C,'not a causal forest')
        C[v].append(i);C[i]=[];Z[i]=O[i]
    edges={e:list(L)for e,L in C.items()}
    E={(i,j)for L in C.values()for i,j in combinations(L,2)}
    need(F<=E,'not local conflict')
    forks=[]
    for i,S in sorted(E-F):
        need(B[S]=='S'and not C[S]and all(t==S or t==i or
             (min(i,t),max(i,t))in F and(min(S,t),max(S,t))in F for t in C[A[i]]),'not a separate fork')
        R=[i]
        while C[R[-1]]:
            need(len(C[R[-1]])==1,'branch on R')
            R.append(C[R[-1]][0])
        need(len(R)==p-1 and all(B[r]=='R'and O[r]==O[S]==1 for r in R),'fork shape')
        forks.append((R,S))
        edges[S].append((i,S))
        for h,r in enumerate(R):
            e=(r,S)
            edges[r].append(e)
            edges[e]=[(R[h+1],S)]if h+1<len(R)else[]
            Z[e]=1
    def event(e,x):
        if type(x)is int:return x
        return x[1]if type(e)is int and e!=x[1] else x[0]
    moves={u:[(event(u,v),v)for v in T]for u,T in edges.items()}
    need(all(len({B[a]for a,v in T})==len(T)for T in moves.values()),'ambiguous label at a cut')
    return moves,Z,forks

def ideals(P,G):
    """Tiny inputs only. Check the operational construction from first principles:
    all one-event extensions with direct causality and hereditary conflict."""
    A=P['parent']
    conflicts=set(P['conflict_seeds'])
    adj=[set()for i in A]
    for x,y in conflicts:adj[x].add(y);adj[y].add(x)
    J={-1:frozenset()}
    todo=[-1]
    for u in todo:
        T=J[u]
        enabled={i for i,j in enumerate(A)if i not in T and (j==-1 or j in T)and not T&adj[i]}
        need({a for a,v in G[u]}==enabled,'illegal extension')
        for a,v in G[u]:
            if v not in J:todo.append(v)
            need(J.setdefault(v,T|{a})==T|{a},'inconsistent ideal')
    need(len(J)==len(G)==len(set(J.values())),'configuration bijection')
    return len(J)

def run(k,p,L,direct=False):
    P=generate(k,p,L)
    G,Z,forks=graph(P)
    n=ideals(P,G)if direct else 0
    ends={-1:{(0,0)}};Q=[-1]
    seen=0;B=P['label']
    for e in Q:
        for v,w in ends[e]:
            need(int(v>=k)==int(w>0)==Z[e],'output')
            need((v>k)==any(B[a]=='P'for a,s in G[e]),'P enablement')
            for a,s in G[e]:
                if s not in ends:Q.append(s);ends[s]=set()
                ends[s].add((steps(k,p,v,B[a]),coarse(k,p,w,B[a])))
                seen+=1
    # All paths into (R_i,S) have the same length, ensuring complete breadth-first sets.
    need(len(Q)==len(G),'reachability')
    need(all(len({v for v,w in h})==1 for h in ends.values()),'erased split')
    need(all({w for v,w in ends[R[-1],S]}==set(range(1,p+1))for R,S in forks),'not all orders')
    M={w for h in ends.values()for v,w in h};E={v for h in ends.values()for v,w in h}
    if L>=k+p+2:need(len(M)==p+1 and len(E)==k+p+1,'missing ordinary class')
    return dict(k=k,p=p,depth=L,events=len(P['label']),seed_conflicts=len(P['conflict_seeds']),
          ideals=len(G),direct_audit=n,moves=sum(map(len,G.values())),replayed_moves=seen,
          forks=len(forks),implemented=[len(M),len(E)],width=max(map(len,ends.values())))

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--parameters',type=int,nargs=3,default=(2,2,12),metavar=('K','P','L'))
    cli.add_argument('--emit',action='store_true',help='print the event forest instead of replaying it')
    a=cli.parse_args()
    print(json.dumps((generate if a.emit else run)(*a.parameters),indent=2))
