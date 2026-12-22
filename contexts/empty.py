"""One-bit reserves vs ordinary controls. Check local diagrams and projection tests."""
from itertools import product
from flip import L,G,U
from lift import insert,match,templates

# R,A,B,X,C,U,T
REP=['','a','b','ab','c','ac','acb']
CL={w:next(i for i,y in enumerate(REP) if set(y)==set(w)) for w in L}
WEIGHTS=[int('a' in w)+int('c' in w) for w in REP]
BASIS=['0132012','1023230']
PHASE={4:['0000111','0202311'],6:['0000222','0101233']}
OTHER={
    4:['0123231','1435513','6788678','99aa4a4','7b88b87'],
    6:['0123231','4533453','6633131','5433453','789aa97']
}


def check_table(rows):
    g,u={},{}
    for row in rows:
        for h,x in CL.items():
            for a in set('abc')-set(h):
                key=(row[x],a)
                insert(g,key+(frozenset(h).intersection(G[a]),),h+a in L)
                if h+a in L:
                    insert(u,key+(frozenset(h).intersection(U[a]),),row[CL[h+a]])
    return len({row[i] for row in rows for i in range(7)})


def columns(m):
    rows=[]
    for r,t in product(range(2),range(m)):
        row={j:(int(b),(t+int(d))%m)
             for j,(b,d) in enumerate(zip(BASIS[r],PHASE[m][r]))}
        assert len(set(row.values()))==7
        rows.append(row)
    assert check_table(rows)==4*m
    assert all(len({row[j] for row in rows})==2*m for j in range(7))
    return rows


def up(R):
    y={b for a,b in R}
    for h in sorted(L,key=len):
        if CL[h] in y:y.update(CL[h+a] for a in 'abc' if h+a in L)
    return y


def active(m,R):
    u,v,w=templates(range(7),R)
    assert all(u[x]==v[y] and w[x]==u[y] for x,y in R)
    if m==4:return u,v,w
    y=up(R)
    if y.intersection(x for x,z in R):
        assert R and all(WEIGHTS[x]>WEIGHTS[z] for x,z in R)
        return None
    t={i:u[i] if i in y else ('t',R,i) for i in range(7)}
    assert not set(t.values()).intersection(v.values())
    assert all(w[x]==t[z] for x,z in R)
    return u,v,w,t


def diagrams(m):
    rows=columns(m)
    pairs={match(a,b) for a,b in product(rows,repeat=2) if a!=b}
    passive=[dict(enumerate(r)) for r in OTHER[m]]
    p=check_table(passive)
    assert p<4*m
    use={}
    for r in pairs:
        assert any(all(t[x]==t[y] for x,y in r) for t in passive)
        case=active(m,r)
        if case:use[r]=case
    k=check_table([t for case in use.values() for t in case])
    assert all(x>=0 for x in WEIGHTS)
    assert all(WEIGHTS[CL[h+a]]-WEIGHTS[i]==int(a in 'ac')
               for h,i in CL.items() for a in 'abc' if h+a in L)
    print('H ordinary: phases/columns/cost/contacts/usable/active/passive',
          m,len(rows),4*m,len(pairs),len(use),k,p)
    # Two copies, including arbitrary differences of initial global counters.
    identity=frozenset((j,j) for j in range(7))
    n=0
    for s,t in product(product(range(len(rows)),repeat=2),repeat=2):
        if s==t:continue
        rr=[identity if a==b else match(rows[a],rows[b]) for a,b in zip(s,t)]
        if not any(r in use for r in rr):
            assert m==6
            assert all(sum(WEIGHTS[i]-WEIGHTS[j] for i,j in contact)>0
                       for contact in product(*rr))
        n+=1
    print('H ordinary: ordered pairs of distinct local row vectors',n)
    return k,p


def reconstruction(n):
    # At the exact lower volume use the two starts of H in each coordinate.
    # The full observation before choosing a start has six classes (T omitted).
    two=[list(map(int,t[:6])) for t in BASIS]
    beta={}
    for r in two:
        for x in (4,5):insert(beta,r[x],int(x==4))
    inputs=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,1,0)]
    role={a:i for i,a in enumerate(inputs)}
    def q(w,r):return tuple(two[i][role[h]] for h,i in zip(w,r))
    rows=list(product(range(2),repeat=n))
    hist=list(product(inputs,repeat=n))
    profiles=set()
    for w in hist:
        z=tuple(q(w,r) for r in rows)
        profiles.add(z)
        assert len(set(z))==2**n
        for j,(d,v,a) in enumerate(w):
            assert (len({beta[t[j]] for t in z})==1)==bool(d)
        w0=[(d,v,0) for d,v,a in w]
        for r,t in zip(rows,z):
            pred=tuple(beta[u]^beta[v] for u,v in zip(q(w0,r),t))
            assert pred==tuple(j for d,v,j in w)
    assert len(profiles)==6**n
    return len(profiles)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    assert CL=={'':0,'a':1,'b':2,'ab':3,'ba':3,'c':4,'ac':5,'ca':5,'acb':6,'cab':6}
    for m in PHASE:diagrams(m)
    print('H ordinary: exact six-role separation at equality, n=1..4',
          [reconstruction(n) for n in range(1,5)])


if __name__=='__main__':check()
