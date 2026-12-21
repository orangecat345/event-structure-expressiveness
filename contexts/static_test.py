"""Check the static background conversion against three separate semantics."""
from itertools import combinations,product
from static_net import System, enumerate_words, cross_check, wiring, layers
from binary import cube
from lift import actions, DUAL, cl, local, insert, lifted, templates, match


def single(net,L,strict):
    n=net.n
    positive=max(3,n) if net.bundle else n
    def q(h):
        tag=net.role(h)
        if tag[0]=='root':return positive if strict else 2
        if not strict:
            if tag[0]=='start':return 0
            last=next(t for t in reversed(h) if t[0]=='x')
            return int(last[2]==tag[2])
        if tag[0]=='start':return tag[1]
        _,i,j=tag
        if tag[0]=='U':return j
        if tag[0]=='W':return i
        if not net.bundle:return j
        return next(a for a in range(max(3,n)) if a!=i and a!=j)
    G,D,seen={},{},{}
    for h,out in L.items():
        F=frozenset(h)
        seen.setdefault(F,set()).add(q(h))
        for e in net.events:
            if e in F:continue
            gv,uv=net.views(e,F)
            insert(G,(q(h),e,gv),e in out)
            if e in out:insert(D,(q(h),e,uv),q(h+(e,)))
    assert max(map(len,seen.values()))==(1 if strict else 2)
    assert len(set().union(*seen.values()))==(positive+1 if strict else 3)


def preserved(net,L):
    assert not net.bundle
    n=net.n
    k=1<<(n-1)
    rows=cube(n)
    allq={}
    for i,j in set(net.edges.values()):
        C=[None]*k
        left={q:r for r,q in enumerate(rows[i])}
        for y,q in enumerate(rows[j]):
            if q in left:
                u=left[q]
                assert u!=y and C[u] is None and C[y] is None
                C[u]=y
                C[y]=k+u
        assert len(set(C))==k and None not in C
        allq[i,j]=C
    def q(h,r):
        tag=net.role(h)
        if tag[0]=='root':return 2*k+r
        if tag[0]=='start':return rows[tag[1]][r]
        _,i,j=tag
        if tag[0]=='U':return allq[i,j][r]
        return r if tag[0]=='V' else k+r
    G,D,seen={},{},{}
    for h,out in L.items():
        F=frozenset(h)
        assert len({q(h,r) for r in range(k)})==k
        for r in range(k):
            z=q(h,r)
            insert(seen,(r,F),z)
            for e in net.events:
                if e in F:continue
                gv,uv=net.views(e,F)
                insert(G,(z,e,gv),e in out)
                if e in out:insert(D,(z,e,uv),q(h+(e,),r))
    assert len(set(seen.values()))==3*k


def choose(k):
    rows,_=lifted(k)
    # Distinct, nonempty matchings in more than one position.
    links=[i for i in range(1,len(rows)) if match(rows[0],rows[i])]
    i=max(links,key=lambda j:len(match(rows[0],rows[j])))
    j=next(t for t in links if t!=i)
    return [rows[0],rows[i],rows[j]]


def joint(net,L,k):
    rows=choose(k)
    bits=list(rows[0])
    maps={('root',):{h:('g',h) for h in bits}}
    for i,row in enumerate(rows):maps['start',i]=row
    for i,j in combinations(range(net.n),2):
        sig=match(rows[i],rows[j])
        for z,table in zip('UVW',templates(bits,sig)):maps[z,i,j]=table
    G,D,seen={},{},{}
    def code(h,b):return maps[net.role(b)][cl(k,h)]
    for h,b in product(DUAL[k],L):
        z=code(h,b)
        F=frozenset(b)
        insert(seen,(cl(k,h),F),z)
        for e in actions(k):
            if e in h:continue
            insert(G,(z,e,local(k,h,e)),h+e in DUAL[k])
            if h+e in DUAL[k]:insert(D,(z,e,None),code(h+e,b))
        for e in net.events:
            if e in F:continue
            gv,uv=net.views(e,F)
            insert(G,(z,e,gv),e in L[b])
            if e in L[b]:insert(D,(z,e,uv),code(h,b+(e,)))
    print(k,'prefix pairs',len(L)*len(DUAL[k]),'guard keys',len(G),
          'update keys',len(D),'codes',len(set(seen.values())))


def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    layers()
    sample={(0,1):(0,1),(0,3):(0,2),(1,2):(1,2),(2,3):(0,1)}
    sizes=[(2,2,{(0,1):(0,1)}),(3,4,sample)]
    for bund in [False,True]:
        for n,v,E in sizes:
            net=System(n,v,E,bund)
            L=enumerate_words(net)
            paths,incidence,marks,classes=cross_check(net,L,True)
            wiring(net,L)
            print('BES' if bund else 'PES','columns',n,'layers',v,'words',len(L),'classes',classes,
                  'marks',marks,'components',paths,'incidence',incidence)
            single(net,L,False)
            single(net,L,True)
            if not bund:preserved(net,L)
            if n==3:
                for k in 'XYZ':joint(net,L,k)
    print('The four-layer sample checks local rules, not the forcing property for three labels.')


if __name__=='__main__':main()
