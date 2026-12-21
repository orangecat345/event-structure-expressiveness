"""A 169-layer forcing graph for three columns and the polynomial size estimates."""
from itertools import product,combinations
from projection import Projection,wire,verify_codes
from static_net import enumerate_words,cross_check


def forcing_three():
    # One color per column pair. Its graph is a union of 13 copies of
    # the circulant on Z/13 with generators 1, -1, 5, -5.
    diff={1,5,8,12}
    def independent(Y):
        return all((x-y)%13 not in diff for x,y in combinations(Y,2))
    assert any(independent(Y) for Y in combinations(range(13),4))
    assert not any(independent(Y) for Y in combinations(range(13),5))
    layers=list(product(range(13),repeat=2))
    index={x:i for i,x in enumerate(layers)}
    E={}
    for label,(a,b) in zip(combinations(range(3),2),[(1,0),(0,1),(2,1)]):
        lines=set()
        for x,y in layers:
            line=tuple(index[(x+a*t)%13,(y+b*t)%13] for t in range(13))
            key=frozenset(line)
            if key in lines:continue
            assert not any(key&old for old in lines)
            lines.add(key)
            for i,j in combinations(range(13),2):
                if (i-j)%13 in diff:
                    edge=tuple(sorted((line[i],line[j])))
                    assert edge not in E
                    E[edge]=label
        assert len(lines)==13
    assert 3*13*4 < len(layers)==169
    assert len(E)==1014
    nbr=[set() for _ in layers]
    for x,y in E:nbr[x].add(y);nbr[y].add(x)
    assert all(len(t)==12 for t in nbr)
    assert all(not nbr[x]&nbr[y] for x,y in E)
    return E


def test_three():
    E=forcing_three()
    net=Projection(3,169,E)
    edges=len(E)
    assert len(net.events)==1+4*169+edges
    assert len(net.option)==0
    # Build the actual component incidence for the whole graph.
    parts=list(net.processes())
    assert all(len(v)==2 and all(len(w)==1 for w in v) or
               len(v)==1 and len(v[0])==2 for v in parts)
    paths=0
    for v,w in E:
        p=E[v,w]
        assert p[0]<p[1]
        # Legal choices when both gates are active.
        from static_net import x,g
        for t,s in ((v,w),(w,v)):
            assert {i for i in range(3) if g(s) not in net.excl[x(t,i)]}==set(p)
        paths+=1
    assert paths==edges
    print('forcing three, 169 layers, 1014 edges, independent capacity 156,',
          len(net.events),'events',len(parts),'static components')
    # Every positive guard or nontrivial update comparison fits the
    # active edge. Exhaust the three possible two-gate restrictions.
    for p in combinations(range(3),2):
        local=Projection(3,2,{(0,1):p})
        L=enumerate_words(local)
        cross_check(local,L,True)
        wire(local,L)
        for mode in ('one','loose','many'):verify_codes(local,L,mode)
    print('three induced column-pair types, one start 4, width two 3, four starts 12')


def size_check():
    from fractions import Fraction
    for c in range(1,1001):
        d=(2*c-1).bit_length()
        n=2**16*c**6*d**3
        p=Fraction(32*c*c*d,n)
        s=n//(2*c)
        assert 0<p<1 and 2*c*s==n
        assert p*s*(s-1)/(2*c)>=4*d*s
        assert (p*n)**3/(3*n)==Fraction(1,6)
    print('polynomial estimates checked for 1..1000 labels')


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    test_three()
    size_check()


if __name__=='__main__':check()
