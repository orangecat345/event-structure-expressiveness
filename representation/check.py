"""Exact finite search, standard library only. No solver or sampling."""
from itertools import product, combinations, permutations
from collections import Counter
import json

def languages(E):
    if not E:
        yield frozenset([''])
    else:
        choices = [[frozenset()] + [frozenset(e+h for h in L)
                    for L in languages(E.replace(e,''))] for e in E]
        for b in product(*choices):
            yield frozenset(['']).union(*b)

def dag(E,L):
    # Canonical vertices, represented by one word each
    reps, state = {}, {}
    for h in sorted(L,key=lambda h:(len(h),h)):
        key = frozenset(h), frozenset(t[len(h):] for t in L if t.startswith(h))
        state[h] = reps.setdefault(key,h)
    return {h:{e:state.get(h+e) for e in E if e not in h}
            for h in reps.values()}

def edges(Q,R,propagate=False):
    pairs = list(combinations(Q,2))
    bad = set()
    for x,y in reversed(pairs):
        if set(x)==set(y):
            bad.add((x,y))
        if set(x)&R != set(y)&R:
            continue
        for a in Q[x].keys() & Q[y].keys():
            s,t = Q[x][a],Q[y][a]
            if (s is None)!=(t is None) or (propagate and
                    ((s,t) in bad or (t,s) in bad)):
                bad.add((x,y))
    return bad

def minimum(Q,R,bad,mode,lo=1):
    # pure graph, partition with update implications, or closed cover
    def solve(k):
        chosen = {}
        def visit(frontier,used):
            if not frontier:
                return dict(chosen)
            (x,c), *tail = frontier
            if (x,c) in chosen:
                return visit(tail,used)
            if any(d==c and ((x,y) in bad or (y,x) in bad) or
                   (mode!='cover' and x==y and c!=d) for y,d in chosen):
                return
            view = frozenset(x)&R
            nxt = {e:t for e,t in Q[x].items() if t is not None}
            keys = [(c,e,view) for e in nxt]
            new = [key for key in keys if key not in U]
            def assign(i,size):
                if i==len(new):
                    chosen[x,c] = True
                    todo = [(t,U[key]) for t,key in zip(nxt.values(),keys)]
                    ans = visit(tail+todo,size)
                    del chosen[x,c]
                    return ans
                for d in range(min(size+1,k)):
                    U[new[i]] = d
                    ans = assign(i+1,max(size,d+1))
                    del U[new[i]]
                    if ans is not None: return ans
            return assign(0,used)
        def graph(seq,used):
            if not seq: return dict(chosen)
            x = seq[0]
            for c in range(min(used+1,k)):
                if any(d==c and ((x,y) in bad or (y,x) in bad) for y,d in chosen):
                    continue
                chosen[x,c]=True
                ans=graph(seq[1:],max(used,c+1))
                del chosen[x,c]
                if ans is not None: return ans
        U = {}
        if mode=='graph':
            return graph(sorted(Q,key=lambda x:-sum(x in p for p in bad)),0)
        return visit([('',0)],1)
    for k in range(lo,len(Q)+1):
        r=solve(k)
        if r is not None:
            return k,r
    raise AssertionError

def costs(E,L,R):
    Q = dag(E,L)
    b=edges(Q,R)
    c=edges(Q,R,True)
    chi=minimum(Q,R,b,'graph')[0]
    chi2=minimum(Q,R,c,'graph',chi)[0]
    local=minimum(Q,R,c,'cover',chi2)[0]
    part=minimum(Q,R,c,'partition',local)[0]
    return chi,chi2,local,part

if __name__=='__main__':
    E='abc'
    counts=Counter()
    examples={}
    for L in languages(E):
        for mask in product([0,1],repeat=len(E)):
            R={a for a,b in zip(E,mask) if b}
            score=costs(E,L,R)
            counts[score]+=1
            for i,key in enumerate(['propagation','cover_gap','split']):
                if score[i]<score[i+1] and (key not in examples or len(L)<len(examples[key]['L'])):
                    examples[key]=dict(L=sorted(L),R=sorted(R),costs=score)
    print(json.dumps(dict(total=sum(counts.values()),distribution={str(k):v for k,v in sorted(counts.items())},
                          examples=examples),indent=2))
