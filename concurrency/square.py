"""Exact deterministic coding on a quotient by declared swaps, no SAT dependencies."""
from itertools import product
L = ('','b','c','ba','ca','cb','bac','cab','cba')

GLOBAL=('','b','c','d','da','ca','cb','dac','cab','cba')
def instances(n,glob=False):
    words=GLOBAL if glob else L
    events='abcd' if glob else 'abc'
    # Only cab ~ cba, and all cross-component steps commute.
    P = list(product(words[:-1],repeat=n))
    ids = {p:i for i,p in enumerate(P)}
    step = []
    for p in P:
        row = []
        for i,h in enumerate(p):
            for e in events:
                t=h+e
                if t=='cba': t='cab'
                row.append(None if e in h else (-1 if t not in words else
                    ids[p[:i]+(t,)+p[i+1:]]))
        step.append(row)
    conflicts=[set() for _ in P]
    for u,p in enumerate(P):
        for v,q in enumerate(P):
            for j,(a,b) in enumerate(zip(step[u],step[v])):
                if a is None or b is None or (a<0)==(b<0):continue
                i,e=divmod(j,len(events))
                mask={'a':'abcd','b':'abcd','c':'','d':'a'}[events[e]] if glob else ''
                if set(p[i])&set(mask)==set(q[i])&set(mask):
                    conflicts[u].add(v)
                    break
    return P,step,conflicts

def solve(n,k,glob=False):
    P,T,bad=instances(n,glob)
    # clique of anchors, all anchor guard vectors are distinct
    code={i:j for j,i in enumerate(i for i,p in enumerate(P) if all(h in ('','b') for h in p))}
    if len(code)>k:return None,0
    calls=0
    def visit(code,used):
        nonlocal calls
        calls+=1
        U={}
        while True:
            old=len(code)
            for i,c in list(code.items()):
                if any(code.get(j)==c for j in bad[i]):return
                for e,t in enumerate(T[i]):
                    if t is None or t<0:continue
                    key=c,e
                    if key in U:
                        u=U[key]
                        if u in code:
                            if t in code and code[t]!=code[u]:return
                            code[t]=code[u]
                        elif t in code:code[u]=code[t]
                    else: U[key]=t
            if len(code)==old: break
        if len(code)==len(P):return code
        best=None
        for i,row in enumerate(T):
            if i in code: continue
            options=[]
            for c in range(min(k,used+1)):
                if any(code.get(j)==c for j in bad[i]):continue
                for e,t in enumerate(row):
                    if t is None or t<0 or (c,e) not in U: continue
                    u=U[c,e]
                    if (u in code and t in code and code[u]!=code[t]):break
                else:options.append(c)
            if not options:return
            score=len(options),sum(t is None for t in row),-sum(t in code for t in row),i
            if best is None or score<best[0]:best=score,i,options
        _,i,options=best
        for c in options:
            ans=visit(code|{i:c},max(used,c+1))
            if ans is not None:return ans
    return visit(code,len(code)),calls

if __name__=='__main__':
    for glob in (False,True):
        for n in (1,2):
            for k in range(2**n,3**n+1):
                m,calls=solve(n,k,glob)
                print('global' if glob else 'local',n,k,bool(m),calls,flush=True)
                if m:break
