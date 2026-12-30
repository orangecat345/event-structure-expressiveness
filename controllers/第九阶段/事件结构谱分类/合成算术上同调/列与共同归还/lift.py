"""Exact dual for the common-column relaxation, plus a matching marginal.
The upper certificate for this relaxation is not a joint machine.
"""
from column import *
from collections import defaultdict
from itertools import combinations
PATS=sorted(U)
TAGS=[(x,C)for C in PATS for x in C]
N=len(TAGS)

def orders():
    G=defaultdict(Counter)
    for j,(x,C)in enumerate(TAGS):
        G[x][j]=1
        for H in combinations(C,2):
            if x in H:G[x,H][j]=1
        if len(C)==3:G[x,C][j]=1
    eq=[G[x]for x in V]
    rules=[]
    # Conditional mass of a subset can only increase under a common deletion.
    for keyt,g in list(G.items()):
        if len(keyt)==4:continue
        x,C=keyt
        for i in range(4):
            if all(y[i]for y in C):
                H=tuple(down(y,i)for y in C)
                new=G[down(x,i),H].copy()
                need(new,'bad target')
                new.subtract(g);rules.append(new)
    # A column realizes <= 1 of the twelve positions, even conditionally.
    K=parse((BASE/'column307.txt').read_text(encoding='ascii'))[-2]
    ids={t:i for i,t in enumerate(TAGS)}
    for p in P:
        kp=[(perm(p,x),cp(p,C))for x,C in K]
        legal(kp)
        new=G[(0,0,0,0)].copy()
        new.subtract(ids[t]for t in kp)
        rules.append(new)
    need((N,len(rules),len(eq))==(2316,2184,81),'sizes')
    return eq,rules

def one(event,eq,rules):
    """Verify a conditionally derived inequality sum slope[C] * mass[C] <= 0."""
    e,k,fee=event['event'],event['scale'],event['price']
    need(all(type(v)is int for v in (e,k,fee))and 0<=e<N and min(k,fee)>0,'event')
    lhs=Counter();rhs=Counter();count=0
    def add(D,g,a):
        for t,v in g.items():D[t]+=a*v
    for j,a in event['weights']:
        need(type(j)is int and type(a)is int and 0<=j<N+2*len(rules)+len(eq),'index')
        need(a>0 or a<0 and j>=N+2*len(rules),'sign')
        count+=1
        if j<N:
            lhs[j]+=a;rhs[j]+=a
        elif j<N+len(rules):
            g=rules[j-N]
            add(lhs,g,a);add(rhs,g,a)
        elif j<N+2*len(rules):
            add(lhs,rules[j-N-len(rules)],-a)
        else:
            add(lhs,eq[j-N-2*len(rules)],a)
            lhs[e]-=a
    lhs[e]-=k
    neg=[t for t,v in lhs.items()if v<0]
    need(all(reason(TAGS[e],TAGS[t])for t in neg),'undominated viable term')
    # E[s_e] equals E[original tag e]. All dropped terms are impossible.
    slope=Counter({TAGS[e][1]:k})
    for t,v in rhs.items():slope[TAGS[t][1]]-=v
    return slope,dict(event=e,price=fee,unit=k,weights=count,impossible=len(neg))

def proof(cert=None):
    if cert is None:cert=json.loads((BASE/'bill44.json').read_bytes())
    need(type(cert['unit']) is int and cert['unit']>0 and cert['fee']==0,'scale')
    eq,rules=orders()
    w={vec(x):v for x,v in cert['rows'].items()}
    h={(i,unpack(C)):t for i,C,t in cert['shifts']}
    valid={(i,C)for C in U if len(C)>1 for i in range(4)if all(x[i]for x in C)}
    need(set(w)<=set(V)and set(h)<=valid,'unknown row')
    need(all(type(t)is int for t in w.values())and all(type(t)is int and t>0 for t in h.values()),'coefficients')
    W=Counter();H=Counter();counters=[];S=Counter()
    for p in P:
        for x,v in w.items():W[perm(p,x)]+=v
        for (i,C),v in h.items():H[((0,)+p).index(i),cp(p,C)]+=v
    for i,C in valid:
        need(all(H[i,C]>=H[i,t]for t in combinations(C,2)),'potential failure')
    for t in cert['events']:
        slope,d=one(t,eq,rules)
        counters.append(d)
        for p in P:
            for C,b in slope.items():S[cp(p,C)]+=d['price']*b
    cap=cert['unit']*len(P)
    scores=Counter()
    for C in U:
        val=sum(W[x]for x in C)-S[C]
        for i in range(4):
            a,b=projections(i,C)
            val+=H[i,b]-H[i,a]
        scores[val]+=1
    need(max(scores)<=cap and sum(W.values())==44*cap,'wrong bound')
    return dict(tags=N,order=len(rules)-len(P),conditional_exclusions=len(P),events=counters,
                coefficients=sum(x['weights']for x in counters),unit=cap,charge=sum(W.values()),
                scores=sum(scores.values()),tight=scores[cap],prices=[44,51])

def sections(tab=None):
    if tab is None:tab=json.loads((BASE/'sections12.json').read_bytes())
    need(len(tab)==12,'size')
    hist=Counter()
    for row in tab:
        need(len(row)==len(V)and all(type(j)is int and 0<=j<len(U)for j in row),'row')
        F={x:PATS[j]for x,j in zip(V,row)}
        for x,C in F.items():
            need(x in C,'anchor')
            hist[x,C]+=1
            for i in range(4):
                if not x[i]:continue
                y=down(x,i)
                need({down(t,i)for t in C if t[i]}<=set(F[y]),'descent')
    need(all(hist[x,C]==hist[C[0],C]for C in U for x in C),'inconsistent marginal')
    mu=Counter({C:hist[C[0],C]for C in U if hist[C[0],C]})
    K=parse((BASE/'column307.txt').read_text(encoding='ascii'))[-2]
    v=check_margins(mu,12,K)
    need(sum(mu.values())==12*44 and max(v)<=12,'wrong upper')
    return dict(sections=len(tab),observations=sum(hist.values()),support=len(mu),marginal=sum(mu.values()),
                multiplicities=dict(sorted(Counter(mu.values()).items())),exclusive=v)

if __name__=='__main__':
    print(json.dumps(dict(dual=proof(),margins=sections()),indent=2))
