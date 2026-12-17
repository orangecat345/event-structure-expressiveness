"""Independent minimization on histories. No DAG, graph, or cover pruning."""
from check import languages, costs, product, Counter, json, permutations
from pathlib import Path

def history_solve(E,L,R,k,full=False,canonical=False):
    H=sorted(L,key=lambda s:(len(s),s))
    view={s:frozenset(s)&R for s in H}
    step={s:{a:s+a in L for a in E if a not in s} for s in H}
    # Full residual fingerprint, computed by bottom-up equality
    ids,intern={},{}
    for s in reversed(H):
        row=tuple((a,ids[s+a]) for a,v in step[s].items() if v)
        ids[s]=intern.setdefault((frozenset(s),row),len(intern))
    def solve(i,mem,guards,updates,code,size):
        if i==len(H): return mem
        h=H[i]
        if h:
            p,e=h[:-1],h[-1]
            key=mem[p],e,frozenset(p) if full else view[p]
        for c in range(min(size+1,k)):
            if h and updates.get(key,c)!=c: continue
            if canonical and code.get(ids[h],c)!=c: continue
            ask={(c,e,view[h]):val for e,val in step[h].items()}
            if any(guards.get(a,b)!=b for a,b in ask.items()): continue
            answer=solve(i+1,mem|{h:c},guards|ask,updates|({key:c} if h else {}),
                         code|{ids[h]:c},max(size,c+1))
            if answer is not None: return answer
    return solve(0,{},{},{},{},0)

def direct(E,L,R,**kw):
    for k in range(1,len(L)+1):
        m=history_solve(E,L,R,k,**kw)
        if m is not None: return k,m
    raise AssertionError

def verify():
    E='abc'
    counts=Counter()
    det=Counter()
    for L in languages(E):
        for bits in product([0,1],repeat=3):
            R={a for a,b in zip(E,bits) if b}
            x,y,z,t=costs(E,L,R)
            got=tuple(direct(E,L,R,**kw)[0] for kw in
                        (dict(full=True),{},dict(canonical=True)))
            assert got==(x,z,t),(L,R,got,x,z,t)
            counts[str((x,y,z,t))]+=1
            rows={(frozenset(s),frozenset(e for e in E if s+e in L)) for s in L}
            if len(rows)==len({frozenset(s) for s in L}):
                det["total"]+=1
                det["split"]+=int(z<t)
    base=json.loads(Path(__file__).with_name('census.json').read_text(encoding='utf-8-sig'))
    assert counts==base['distribution'] and sum(counts.values())==8000
    print('Cross-checked 8000 cases, 24000 exact minima.')
    for key,ex in base['examples'].items():
        L,R=ex["L"],set(ex["R"])
        print(key, direct(E,L,R),direct(E,L,R,canonical=True))
    assert det==dict(total=4480,split=6)
    print('Set determined',dict(det))
    A=['','b','ba','bac','c','ca','cab','cb','cba']
    assert costs(E,A,set())==(2,2,2,3)
    print('Set witness',direct(E,A,set()),direct(E,A,set(),canonical=True))
    A4=set(A)|{h[:i]+'d'+h[i:] for h in A for i in range(len(h)+1)}
    assert costs('abcd',A4,set())==(2,2,2,3)
    # Independent enabled fourth event anywhere, including after both full histories
    L=base['examples']['split']['L']
    D=set(L)|{h[:i]+'d'+h[i:] for h in L for i in range(len(h)+1)}
    assert costs('abcd',D,{'b'})==(2,2,2,3)
    print('Independent d extension verified.')
    tests=0
    for n in range(2,5):
        E='abcd'[:n]
        for k in range(1,n):
            L={''.join(s) for j in range(k+1) for s in permutations(E,j)}
            for m in range(n+1):
                R=set(E[m:])
                assert direct(E,L,R,full=True)[0]==1+int(m>0)
                assert direct(E,L,R)[0]==1+min(k,m)
                tests+=1
    print(tests,'single quota parameter triples verified.')

if __name__=='__main__':
    verify()
