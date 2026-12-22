"""Minimum saturated single-choice palettes of three- and four-corner experiments."""
from itertools import combinations,permutations,product
from empty import REP,CL,OTHER,check_table,up,columns
from lift import templates,match,insert
from projection import Projection,wire,verify_codes
from static_net import enumerate_words,cross_check


def direction(r):
    return not up(r).intersection(x for x,y in r)


def test(x,y,raw):
    # No assumptions on the unused T codes beyond the compulsory b(U) for U in R.
    r={(a,b) for a,q in enumerate(x) for b,v in enumerate(y) if q==v}
    if raw:return direction(r) or direction({(b,a) for a,b in r})
    return {a for a,b in r}.isdisjoint(b for a,b in r)


def count(sizes,offset,raw):
    k=sum(sizes)
    next_i=[]
    beta0=[]
    for n,s in zip(sizes,offset):
        lo=len(next_i)
        next_i.extend(lo+(i+1)%n for i in range(n))
        beta0.extend(lo+j for j in range(0,n,2))
        beta0.extend(k+lo+j for j in range(s,n,2))
    rows=[]
    for i in range(k):
        opts={}
        for c in beta0:
            u=next_i[c%k]+k*(c//k)
            values=(i,next_i[i],k+i,k+next_i[i],c,u)
            if len(set(values))<6:continue
            # If U belongs to the upper half, drop T and all its incidence tests.
            opts[c]=values+((k+u,) if u<k else ())
        rows.append(opts)
    candidates=hits=0
    # All permutations are tried. No external search program or symmetry solver.
    for p in permutations(beta0):
        if not all(c in row for c,row in zip(p,rows)):continue
        candidates+=1
        matrix=[row[c] for c,row in zip(p,rows)]
        if all(test(x,y,raw) for x,y in combinations(matrix,2)):hits+=1
    assert hits==0
    return candidates


def lower():
    # No 2-cycles (R,A would form a two-way contact), all cycles even.
    for sizes,raw in [((4,),False),((6,),False),((8,),True),((4,4),True)]:
        outputs=[count(sizes,offset,raw) for offset in product(range(2),repeat=len(sizes))]
        print('Corner lower:',len(sizes),sizes,'four' if raw else 'three',
              'candidates by orientation',outputs,'survive',0)


def ten():
    def row(i):
        def c(d,b):return (i+d)%10+10*b
        return dict(enumerate((c(0,0),c(1,0),c(0,1),c(1,1),c(3,1-i%2),
                               c(4,1-i%2),c(4,i%2))))
    z=[row(i) for i in range(10)]
    assert check_table(z)==20
    assert all(len(set(r.values()))==7 for r in z)
    assert all(len({r[i] for r in z})==10 for i in range(7))
    return z


def select(z,i,j):
    r=match(z[i],z[j])
    if not direction(r):i,j=j,i
    assert direction(match(z[i],z[j]))
    return i,j


def special(r):
    u,v,w=templates(range(7),r)
    y=up(r)
    t={i:u[i] if i in y else ('t',r,i) for i in u}
    assert set(v.values()).isdisjoint(t.values())
    assert all(u[a]==v[b] and w[a]==u[b]==t[b] for a,b in r)
    return u,v,w,t


def upper():
    z=ten()
    passive=[dict(enumerate(r)) for r in OTHER[6]]
    assert check_table(passive)==11
    direct={select(z,i,j) for i,j in combinations(range(10),2)}
    assert len(direct)==45
    relations={match(z[i],z[j]) for i,j in direct}
    terminal=check_table([t for r in relations for t in special(r)])
    for i,j in product(range(10),repeat=2):
        if i==j:continue
        r=match(z[i],z[j])
        assert any(all(t[a]==t[b] for a,b in r) for t in passive)
    cycles=[(i,j,k) for i,j,k in permutations(range(10),3)
            if i<min(j,k) and {(i,j),(j,k),(k,i)}<=direct]
    print('Corner upper: ten rows, 20 codes, oriented pairs, cycles, relations, active, passive',
          len(direct),len(cycles),len(relations),terminal,11)
    assert cycles
    total=0
    for x,y in combinations(product(range(10),repeat=2),2):
        j=0 if x[0]!=y[0] else 1
        if (x[j],y[j]) not in direct:x,y=y,x
        assert match(z[x[j]],z[y[j]]) in relations
        total+=1
    print('Corner upper: first differing coordinate on unordered pairs at n=2',total)
    return direct,cycles[0]


def circuit():
    # Test that extra wires from adjacent edges cause no clash.
    z=ten()
    oriented,cycle=upper()
    # Run the full static product on a three-column cyclic subnetwork first.
    u,v,w=cycle
    small=Projection(3,4,{(0,1):(0,1),(0,2):(1,2),(0,3):(2,0)})
    L=enumerate_words(small)
    wire(small,L)
    sizes=cross_check(small,L,True)
    for mode in ('one','loose','many'):verify_codes(small,L,mode)
    assert joint(small,L,[z[u],z[v],z[w]])==1760
    print('Corner cycle:',(u,v,w),'words/components/incidences/marks/classes',len(L),*sizes)
    # The bipartite restrictions below are not the universal forcing graph.
    count=0
    for p in sorted(oriented):
        net=Projection(10,2,{(0,1):p})
        L=enumerate_words(net)
        wire(net,L)
        verify_codes(net,L,'one')
        count+=joint(net,L,z)
    print('Corner ten rows: all 45 edge restrictions, joint history pairs',count)


def joint(net,L,z):
    def code(h,x):
        role=net.role(h)
        if role[0]=='root':return ('root',x)
        if role[0]=='start':return ('column',z[role[1]][x])
        return ('corner',end[role][x])
    end={}
    for i,j in net.edges.values():
        for name,r in zip('UVWT',special(match(z[i],z[j]))):end[name,i,j]=r
    g,f,s={},{},{}
    for h in L:
        F=frozenset(h)
        for x in range(7):
            q=code(h,x)
            insert(s,(F,x),q)
            for e in net.events:
                if e in F:continue
                gv,uv=net.views(e,F)
                insert(g,(q,e,gv),e in L[h])
                if e in L[h]:insert(f,(q,e,uv),code(h+(e,),x))
    # Check all H-side keys on the actual background columns and corners.
    check_table([{x:code(h,x) for x in range(7)} for h in L])
    return len(L)*len(CL)


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    lower()
    assert check_table(columns(4))==16
    circuit()


if __name__=='__main__':check()
