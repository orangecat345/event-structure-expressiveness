"""Small cyclic tables and ordinary prime contexts attaining low marginal cost."""
from itertools import combinations, product
from lift import DUAL, cl, actions, local, insert, verify_local, templates, match

# word order, base codes, offsets, modulus
DATA={
 'Y': (['','a','b','ab','ac','bc','abc','bca'],
       ['02224444','13341133'],['00010011','00001111'],3),
 'Z': (['','b','d','da','db','dc','dbc','dab'],
       ['02405362','13524630'],['00011211','00001032'],4)
}

def compact(k,modulus=None):
    words,base,ph,d=DATA[k]
    if modulus:d=modulus
    if k=='Z' and d==6:ph=['00011311','00001042']
    P=[tuple(int(a[j]) for a in base) for j in range(len(words))]
    Q=list(dict.fromkeys(P))
    H={w:Q.index(t) for w,t in zip(words,P)}
    rows=[]
    for r,i in product((0,1),range(d)):
        m={}
        for j,w in enumerate(words):
            insert(m,H[w],(int(base[r][j]),(int(ph[r][j])+i)%d))
        assert len(set(m.values()))==len(Q)
        rows.append(m)
    raw=[{h:z[v] for h,v in H.items()} for z in rows]
    verify_local(k,raw)
    for h in words:assert len({row[h] for row in raw})==2*d
    cost=len({q for z in rows for q in z.values()})
    assert cost==d*(5 if k=='Y' else 7)
    return H,rows

def future(k,H,S):
    S=set(S)
    while True:
        t=len(S)
        for w,r in H.items():
            if r in S:S.update(H[cl(k,w+a)] for a in actions(k) if w+a in DUAL[k])
        if t==len(S):return S


def contacts(rows):
    return {match(u,v) for u,v in product(rows,repeat=2) if u!=v}

def good(k,H,R):
    return not ({x for x,y in R}&future(k,H,{y for x,y in R}))

def weight(k,h):
    return len(h)+(2 if k=='Z' and 'b' in h else 0)

def expand(k,H,row):
    return {w:row[i] for w,i in H.items()}


PASSIVE={
 'Y':['01122','01201','01222'],
 'Z':['01203111','01212331','01234100']
}


def passive(k,H,R):
    for i,t in enumerate(PASSIVE[k]):
        if all(t[x]==t[y] for x,y in R):return {j:(i,int(t[j])) for j in range(len(t))}
    raise AssertionError(R)


def special(k,H,R):
    up=future(k,H,{y for x,y in R})
    U,V,W=templates(tuple(sorted(set(H.values()))),R)
    T={i:U[i] if i in up else ('T',R,i) for i in U}
    assert set(T.values()).isdisjoint(V.values())
    assert all(U[a]==V[b] and W[a]==T[b]==U[b] for a,b in R)
    verify_local(k,[expand(k,H,t) for t in (U,V,W,T)])
    return U,V,W,T


def certify(k):
    H,cols=compact(k)
    R=contacts(cols)
    valid={r for r in R if good(k,H,r)}
    cost=0
    for r in valid:cost+=len({v for t in special(k,H,r) for v in t.values()})
    weights={}
    for h,l in H.items():insert(weights,l,weight(k,h))
    for r in R-valid:assert r and all(weights[x]>weights[y] for x,y in r)
    variants=[passive(k,H,r) for r in R]
    verify_local(k,[expand(k,H,t) for t in variants])
    prices=len({v for t in variants for v in t.values()})
    assert prices==(9 if k=='Y' else 13)
    print(k,'folded classes',len(weights),'ordered contacts',len(R),
          'usable',len(valid),'active codes',cost,'passive codes',prices)
    return cost,prices


# Each item is (contact relation, U row, V row, W row).
# Columns refer to four phases of the two base rows, code 4*base+phase.
TERMINALS={
 'Y':[
 (((0,3),(1,4)),[4,12,16,5,13],[7,15,19,4,12],[5,13,17,6,14]),
 (((1,2),(3,4)),[0,8,9,16,17],[3,11,8,19,16],[1,9,10,17,18]),
 (((2,3),),[20,21,22,16,17],[23,24,24,22,22],[4,12,16,5,13]),
 (((2,4),),[20,21,22,16,17],[23,24,24,22,22],[5,13,17,6,14])],
 'Z':[
 (((0,3),(1,7)),[0,8,16,1,21,14,25,9],[3,11,19,0,20,13,24,8],[1,9,17,2,22,15,26,10]),
 (((0,7),(5,1)),[4,12,20,8,17,24,15,2],[28,24,29,30,31,13,0,4],[2,10,18,3,23,12,27,11]),
 (((1,3),),[32,30,22,10,19,26,13,0],[28,24,29,30,31,13,0,4],[2,10,18,3,23,12,27,11]),
 (((1,6),),[7,15,23,11,16,27,14,1],[4,12,20,8,17,24,15,2],[6,14,22,10,19,26,13,0]),
 (((2,4),(3,7),(5,6)),[0,8,16,1,21,14,25,9],[7,15,23,11,16,27,14,1],[5,13,21,9,18,25,12,3])]
}


def finite(k):
    H,base=compact(k,4)
    d=4 if k=='Y' else 6
    h,extra=compact(k,d)
    assert h==H
    start=[{i:4*b+p for i,(b,p) in t.items()} for t in base]
    start+=[{i:('new',b,p) for i,(b,p) in t.items()} for t in extra]
    root={i:('root',i) for i in set(H.values())}
    def diagram(i,j):
        R=match(start[i],start[j])
        for r,U,V,W in TERMINALS[k]:
            if R<=set(r):return U,V,W
            if all((b,a) in r for a,b in R):return U,W,V
        raise AssertionError(R)
    terminal={(i,j):diagram(i,j) for i,j in combinations(range(len(start)),2)}
    rows=start+[root]+[u for triple in terminal.values() for u in triple]
    verify_local(k,[expand(k,H,t) for t in rows])
    cost=len({t[v] for t in rows for v in root})
    assert cost==(50 if k=='Y' else 83)
    assert len(set(root.values()))==len(root)
    assert all(not set(root.values())&{row[h] for h in root} for row in rows if row is not root)
    for (i,j),(U,V,W) in terminal.items():
        assert set(V).isdisjoint(W)
        # The only duplicate second-choice keys at the two gates.
        for A,B in ((U,V),(W,U)):
            keys={}
            for row,out in ((start[i],A),(start[j],B)):
                for h in root:insert(keys,row[h],out[h])
    return H,root,start,terminal,cost

def replay_edges(k):
    # Any update involving a second choice has a unique pair of gates.
    # Replay the full n-column restriction to those two layers, for EVERY pair.
    from static_net import System, enumerate_words
    H,root,start,terminal,cost=finite(k)
    n=len(start)
    histories=0
    for (i,j),branches in terminal.items():
        net=System(n,2,{(0,1):(i,j)},False)
        L=enumerate_words(net)
        def row(tag):
            if tag[0]=='root':return root
            if tag[0]=='start':return start[tag[1]]
            return branches['UVW'.index(tag[0])]
        state={h:row(net.role(h)) for h in L}
        query,write,seen={},{},{}
        for h,enabled in L.items():
            F=frozenset(h)
            # A class is one occurrence set in this prime system.
            for u in set(H.values()):
                insert(seen,(u,F),state[h][u])
            for e in net.events:
                if e in F:continue
                gv,uv=net.views(e,F)
                for u in root:
                    code=state[h][u]
                    insert(query,(code,e,gv),e in enabled)
                    if e in enabled:
                        insert(write,(code,e,uv),state[h+(e,)][u])
        histories+=len(L)*len(DUAL[k])
    print(k,n,'columns, two-gate restrictions',len(terminal),'local word pairs',histories,
          'codes',cost,'separate',(3 if k=='Y' else 4)*(n+1))


def check_product(kinds):
    # Every ordered pair of different underlying product rows. The
    # inequality is necessary for nonempty contact in length-sorted order.
    factors=[compact(k) for k in kinds]
    choices=list(product(*[range(len(rows)) for H,rows in factors]))
    keys=list(product(*[sorted(set(H.values())) for H,rows in factors]))
    weights=[]
    for k,(H,rows) in zip(kinds,factors):
        v={}
        for h,q in H.items():insert(v,q,weight(k,h))
        weights.append(v)
    checked=0
    for a,b in product(choices,repeat=2):
        if a==b:continue
        relations=[]
        for i,(H,rows) in enumerate(factors):
            r,s=rows[a[i]],rows[b[i]]
            if r==s:relations.append(frozenset((x,x) for x in r))
            else:relations.append(match(r,s))
        active=next((i for i,(k,r) in enumerate(zip(kinds,relations))
                     if a[i]!=b[i] and good(k,factors[i][0],r)),None)
        if active is None:
            assert all(sum(w[x] for w,(x,y) in zip(weights,p)) >
                       sum(w[y] for w,(x,y) in zip(weights,p))
                       for p in product(*relations))
            continue
        # Materialize the product maps on the folded classes.
        legs=[]
        for i,(k,r) in enumerate(zip(kinds,relations)):
            H=factors[i][0]
            legs.append(special(k,H,r) if i==active else [passive(k,H,r)]*4)
        U,V,W,T=[{h:tuple(z[j][v] for v,z in zip(h,legs)) for h in keys} for j in range(4)]
        assert set(V.values()).isdisjoint(T.values())
        for p in product(*relations):
            x,y=zip(*p)
            assert U[x]==V[y] and W[x]==U[y]==T[y]
        checked+=1
    print('weighted',kinds,'distinct ordered pairs',len(choices)*(len(choices)-1),
          'with an active coordinate',checked)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for k in DATA:
        certify(k)
        replay_edges(k)
    for kinds in ('YY','YZ','ZZ'):check_product(kinds)


if __name__=='__main__':check()
