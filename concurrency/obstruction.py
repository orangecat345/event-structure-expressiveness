"""Local certificates for a positive asymptotic price under partial observation."""
from rigidity import *

def quotient(E,L,pairs):
    same={z:{z} for z in L}
    for a,b in pairs:
        both=same[a]|same[b]
        for c in both:same[c]=both
    tr={h:min(same[h]) for h in L}
    return {h:{a:tr.get(h+a) for a in E if a not in h}
            for h in sorted(set(tr.values()),key=lambda s:(len(s),s))}

def incompatible(Q,G,U):
    bad=set()
    for x,y in reversed(list(combinations(Q,2))):
        for a in Q[x].keys() & Q[y].keys():
            p,q=Q[x][a],Q[y][a]
            if p is None or q is None:
                if p!=q and set(x)&G[a]==set(y)&G[a]:break
            elif set(x)&U[a]==set(y)&U[a] and frozenset((p,q)) in bad:break
        else:continue
        bad.add(frozenset((x,y)))
    return bad

def possible(Q,U,bad,base,probe):
    H=list(Q)
    def rec(i,S):
        if i==len(H):return True
        h=H[i]
        opts=(h,) if h not in probe else base
        for a in opts:
            need=S[h]|{a}
            if any(frozenset(p) in bad for p in combinations(need,2)):continue
            nxt=S.copy()
            for e,t in Q[h].items():
                if t is None:continue
                nxt[t]=nxt[t]|{Q[v][e] for v in need if Q[v].get(e) is not None
                              and set(v)&U[e]==set(h)&U[e]}
            if rec(i+1,nxt):return True
        return False
    return rec(0,{h:{h} for h in H})

def certificate(Q,G,U,k):
    bad=incompatible(Q,G,U)
    best=None
    for base in combinations(Q,k):
        if "" not in base or not all(frozenset(p) in bad for p in combinations(base,2)):continue
        probe=set(Q)-set(base)
        if possible(Q,U,bad,base,probe):continue
        for h in Q:
            if h in probe and not possible(Q,U,bad,base,probe-{h}):probe.remove(h)
        if best is None or len(probe)<len(best[1]):best=base,sorted(probe)
    return best

def check():
    stats=Counter()
    for L in languages('abc'):
        Q=dag('abc',L)
        pairs=swaps(L,False)
        if not pairs:continue
        for bits in product([0,1],repeat=3):
            R=frozenset(a for a,b in zip('abc',bits) if b)
            bad=edges(Q,R,True)
            k=minimum(Q,R,bad,'cover')[0]
            if k==minimum(Q,R,bad,'partition',k)[0]:continue
            from census import feasible
            if feasible(L,R,k,pairs):continue
            views=dict.fromkeys('abc',R)
            cert=certificate(quotient('abc',L,pairs),views,views,k)
            stats[(k,len(cert[1]) if cert else 0)]+=1
    assert stats==Counter({(2,0):51,(3,0):42,(2,3):12})
    print(stats)
    G=dict(a=set('abcd'),b=set('abcd'),c=set(),d={'a'})
    print(certificate(quotient('abcd',GLOBAL,[('cab','cba')]),G,dict.fromkeys('abcd',set()),2))
if __name__=='__main__':check()
