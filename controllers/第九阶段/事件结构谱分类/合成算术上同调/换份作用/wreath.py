"""All signed-permutation subgroups, all invariant translation spaces, all
affine lifts. The kernel and quotient are kept separate throughout.
Indices at the output are used: g(x)[j] = sign[j]*x[perm[j]] + shift[j].
"""
from itertools import permutations,product
from functools import lru_cache
from collections import Counter,deque
from math import factorial
from pathlib import Path
import json,hashlib,sys

BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent))
from basis import need
import monodromy,moduli

def signed(n):
    return [(p,s)for p in permutations(range(n))for s in product((1,-1),repeat=n)]

def compose(g,h):
    p,s=g;r,t=h
    return tuple(r[i]for i in p),tuple(a*t[i]for a,i in zip(s,p))

def act(g,x):
    p,s=g
    return tuple(a*x[i]%3 for a,i in zip(s,p))

def plus(x,y):
    return tuple((a+b)%3 for a,b in zip(x,y))

def sub(x,y):
    return tuple((a-b)%3 for a,b in zip(x,y))

def close(T,gens,start=(0,)):
    K=set(start);todo=list(K)
    for a in todo:
        for g in gens:
            b=T[a][g]
            if b not in K:K.add(b);todo.append(b)
    return frozenset(K)

def subgroup_list(T):
    # Every minimal missing supergroup has a one-generator extension.
    # One representative of each H double coset suffices.
    one=frozenset((0,));known={one:()}
    todo=[one];n=len(T)
    for H in todo:
        pending=set(range(n))-H
        while pending:
            x=min(pending)
            rest={T[h][x]for h in H}
            while rest:
                v=min(rest)
                coset={T[v][h]for h in H}
                pending-=coset;rest-=coset
            gens=(*known[H],x)
            B=close(T,gens,H)
            if B not in known:
                known[B]=gens
                todo.append(B)
    return [(K,known[K])for K in todo]

class Action:
    def __init__(self,n):
        self.n=n
        self.R=signed(n)
        who={a:i for i,a in enumerate(self.R)}
        self.T=[[who[compose(g,h)] for h in self.R]for g in self.R]
        self.V=tuple(product(range(3),repeat=n))
        cols={x:i for i,x in enumerate(self.V)}
        self.A=[[cols[act(g,x)]for x in self.V]for g in self.R]
        self.P=[[cols[plus(x,y)]for y in self.V]for x in self.V]
        self.D=[[cols[sub(x,y)]for y in self.V]for x in self.V]
        self.groups=subgroup_list(self.T)
        self.subspaces=[Subspace(self,U)for U,G in subgroup_list(self.P)]
        need(len(self.R)==2**n*factorial(n) and
             len(self.subspaces)==[0,2,6,28,212][n],'size')

class Subspace:
    def __init__(self,B,U):
        self.B=B;self.U=U
        self.rank={3**i:i for i in range(B.n+1)}[len(U)]
        self.quot=[min(B.P[x][i]for i in U)for x in range(len(B.V))]
        self.Q=sorted(set(self.quot))
        self.stab=frozenset(g for g,p in enumerate(B.A)if all(p[u]in U for u in U))
        self.support=frozenset(j for j in range(B.n)if any(B.V[u][j]for u in U))
        self.trans=[]
        span={0}
        for t in sorted(U):
            if t in span:continue
            self.trans.append(t)
            span.update({B.P[j][k]for j in span for k in (t,B.P[t][t])})
        need(span==U and len(self.trans)==self.rank,'translation basis')

    def derivations(self,K,gens):
        """Solve b(gh) = b(g) + g b(h) in V/U along Cayley edges."""
        B=self.B;Q=self.Q;pi=self.quot
        P=B.P;T=B.T;A=B.A
        # Use relations involving short words first.
        edges=[]
        todo=[0];seen={0}
        for g in todo:
            for j,h in enumerate(gens):
                gh=T[g][h];first=gh not in seen
                if first:seen.add(gh);todo.append(gh)
                edges.append((g,j,gh,first))
        need(seen==K,'wrong generators')
        for values in product(Q,repeat=len(gens)):
            b={0:0}
            for g,j,gh,first in edges:
                t=pi[P[b[g]][A[g][values[j]]]]
                if first:b[gh]=t
                elif b[gh]!=t:break
            else:yield b

    def reduced(self,K,gens):
        """Small quotient action. Normalize on a subgroup of index one or three.
        All candidates are tested on Cayley edges, then restored by coboundaries.
        """
        B=self.B;Q=self.Q;pi=self.quot
        P=B.P;T=B.T;A=B.A
        maps=set()
        K0=sorted(K)
        if len(K)%3:
            # Direct averaging gives a global fixed coset.
            raw=[{g:0 for g in K0}]
        else:
            # The stabilizer of one point (3 copies) or one of three
            # pairings (4 copies) is a 2-group of index three.
            def stay(g):
                p=B.R[g][0]
                return p[0]==0 if B.n==3 else p[0]//2==p[1]//2
            L=[g for g in K0 if stay(g)]
            need(3*len(L)==len(K),'index three')
            a=next(g for g in K0 if not stay(g) and not stay(T[g][g]))
            layer={T[t][u]:i for i,t in enumerate((0,a,T[a][a]))for u in L}
            need(layer.keys()==K,'wrong cosets')
            raw=[]
            for x in Q:
                cells=(0,x,pi[P[x][A[a][x]]])
                b={g:cells[layer[g]]for g in K0}
                if all(b[T[g][h]]==pi[P[b[g]][A[g][b[h]]] ]for g in K0 for h in gens):
                    raw.append(b)
        for b in raw:
            for x in Q:
                w=tuple(pi[P[b[h]][B.D[x][A[h][x]]]]for h in gens)
                if w in maps:continue
                maps.add(w)
                yield {g:pi[P[b[g]][B.D[x][A[g][x]]]]for g in K0}

    def analyze(self,K,gens,b,check):
        B=self.B;R=B.R;A=B.A;P=B.P
        # Common fixed points of the affine action on the translation quotient.
        fixed=[x for x in self.Q if all(self.quot[P[A[h][x]][b[h]]]==x for h in gens)]
        # A stabilizer rotating one lane witnesses a nonzero integral class.
        bad={j for j in range(B.n)if j in self.support or
             any(R[h][0][j]==j and R[h][1][j]==1 and B.V[b[h]][j]for h in K)}
        nontrivial=int(not fixed)
        need(bool(bad)==(self.rank>0 or nontrivial),'class test')
        index=len(K)*len(self.U)
        direct=(self.rank==0 and bool(fixed))
        expected=3**(self.rank+nontrivial)
        if check:
            # Independently enumerate actual points, not only linear cosets.
            lifts=[(h,P[b[h]][u])for h in K for u in self.U]
            need(len(set(lifts))==index,'distinct lifts')
            for h,t in lifts:
                for k in gens:
                    l=B.T[h][k];s=P[t][A[h][b[k]]]
                    need(l in b and self.quot[s]==b[l],'affine closure')
            point=0;least=index;seen=set()
            for x in range(len(B.V)):
                if x in seen:continue
                orb={P[A[h][x]][t]for h,t in lifts}
                need(x in orb and not seen&orb,'partition')
                seen.update(orb)
                least=min(least,len(orb))
                point+=int(len(orb)==1)
            need(bool(point)==direct and least==expected,'orbit or fixed points')
            f=[(R[h][0],R[h][1],B.V[b[h]])for h in gens]
            f.extend((R[0][0],R[0][1],B.V[u])for u in self.trans)
            row=monodromy.solve(B.n,[dict(perm=list(p),sign=list(s),shift=list(x))for p,s,x in f])
            d,e,c,w=moduli.measure(B.n,f,3)
            need(row['bad']==len(bad) and row['fixed_directions']==point==c and
                 d==e==(3 if bad else 1),'generator diagnostic')
            for j in range(B.n):
                roots=[t for t in range(3)if all((R[h][1][j]*t+B.V[k][j])%3==t
                       for h,k in lifts if R[h][0][j]==j)]
                need(bool(roots)==(j not in bad),'root test')
        return (len(bad),self.rank,nontrivial,index)

def census(n,verbose=False,check=True):
    B=Action(n)
    by=Counter();orbit=Counter();bad=Counter();sizes=Counter()
    count=0;cases=0;digest=hashlib.sha256()
    for U in B.subspaces:
        for K,gens in B.groups:
            if not K<=U.stab:continue
            cases+=1;nb=0
            lifts=sorted(U.reduced(K,gens),key=lambda b:tuple(b[g]for g in gens))
            if n<=3 or len(U.Q)**len(gens)<=4096:
                need(lifts==list(U.derivations(K,gens)),'all assignments')
            for b in lifts:
                z,r,t,s=U.analyze(K,gens,b,check)
                by[z,r,t]+=1;bad[z]+=1
                orbit[3**(r+t)]+=1;sizes[s]+=1
                digest.update(str((tuple(sorted(U.U)),tuple(sorted(b.items())),z,r,t)).encode('ascii')+b"\n")
                count+=1;nb+=1
            need(nb in [3**i for i in range(n*len(gens)+1)],'cocycle vector space')
        if verbose and not cases%30:print('fibre',n,count,cases,file=sys.stderr)
    return dict(copies=n,ambient=len(B.T)*len(B.V),linear=len(B.groups),
                subspaces=len(B.subspaces),invariant_pairs=cases,groups=count,bad=dict(sorted(bad.items())),
                minimum_orbit=dict(sorted(orbit.items())),size=dict(sorted(sizes.items())),
                rows=[[*k,v]for k,v in sorted(by.items())],digest=digest.hexdigest())

if __name__=='__main__':
    for n in list(map(int,sys.argv[1:]))or (1,2,3,4):
        print(json.dumps(census(n)),flush=True)
