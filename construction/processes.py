"""Visible-action rules for the small deterministic terms in the comparison."""
from itertools import product
from math import prod
from models import cost,old


def step(p):
    tag,*args=p
    if tag=='stop':return {}
    if tag=='prefix':return {args[0]:args[1]}
    assert tag in ('choice','interleave')
    out={}
    for i,q in enumerate(args):
        for a,v in step(q).items():
            assert a not in out
            out[a]=v if tag=='choice' else (tag,*args[:i],v,*args[i+1:])
    return out


def compare():
    def chain(w):
        return ('prefix',w[0],chain(w[1:])) if w else ('stop',)
    def term(p):
        return ('choice',('prefix','a',p),chain('bca'))
    P=term(('interleave',chain('b'),chain('c')))
    Q=term(('choice',chain('bc'),chain('cb')))
    todo=[('',P,Q)]
    L=set()
    relation=set()
    while todo:
        w,x,y=todo.pop()
        L.add(w)
        relation.add((x,y))
        sx,sy=step(x),step(y)
        assert sx.keys()==sy.keys()
        todo.extend((w+a,sx[a],sy[a]) for a in sx)
    assert L=={w[:i] for w in ('abc','acb','bca') for i in range(4)}
    pair=[('abc','acb')]
    assert cost(L,False)==2 and cost(L,True)==3
    assert not old.feasible(L,frozenset(),2,pair)
    assert old.feasible(L,frozenset(),3,pair)
    print('P,Q bisimulation pairs',len(relation),'prefixes',len(L),'free/diamond',2,3)


def chains(lengths,masks):
    # Guard sees its local mask. Update sees just its event and the store.
    # Cut 0..l-1 into constant-observation intervals and reuse the same palette.
    def view(i,j):return masks[i]&((1<<j)-1)
    sizes=[]
    for i,l in enumerate(lengths):
        groups={}
        for j in range(l):groups.setdefault(view(i,j),[]).append(j)
        B=max(map(len,groups.values()))
        sizes.append(B)
        # Two different positions in the largest block disagree at a fresh event.
        block=max(groups.values(),key=len)
        for k in block:
            for j in block:
                if j<k:assert view(i,j)==view(i,k) and j<k+1<=l
    def encode(q):return tuple(j%B for j,B in zip(q,sizes))
    g,u={},{}
    for q in product(*(range(l+1) for l in lengths)):
        z=encode(q)
        for i,j in enumerate(q):
            for a in range(j+1,lengths[i]+1):
                key=(i,a,z,view(i,j))
                assert g.setdefault(key,a==j+1)==(a==j+1)
            if j<lengths[i]:
                dest=encode((*q[:i],j+1,*q[i+1:]))
                assert u.setdefault((i,j+1,z),dest)==dest
    return prod(sizes)


def allocate(lengths,budget):
    """Return the minimum code count and one allocation of local guard flags."""
    assert budget>=0 and min(lengths)>=1
    table=[(1,())]*(budget+1)
    for l in lengths:
        table=[min((table[k-b][0]*((l+b)//(b+1)),table[k-b][1]+(b,))
                   for b in range(min(l,k+1))) for k in range(budget+1)]
    cost,allocation=table[budget]
    masks=tuple(sum(1<<((j*l)//(b+1)-1) for j in range(1,b+1))
                for l,b in zip(lengths,allocation))
    return cost,masks


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    compare()
    checked=0
    for lengths in product(range(1,5),repeat=2):
        sample=[]
        for masks in product(*(range(1<<(l-1)) for l in lengths)):
            K=chains(lengths,masks)
            assert 1<=K<=prod(lengths)
            sample.append((sum(x.bit_count() for x in masks),K))
            checked+=1
        for k in range(sum(lengths)-1):
            K,masks=allocate(lengths,k)
            assert K==min(v for b,v in sample if b<=k)==chains(lengths,masks)
            assert sum(x.bit_count() for x in masks)<=k
    print('Chain pairs and masks',checked)
    print('Optimal K by budget (4,3)',[allocate((4,3),k)[0] for k in range(6)])
    for n in range(1,21):
        expected=12**(n//2)*4**(n%2)
        assert allocate((4,3)*n,2*n)[0]==expected
    print('Repeated (4,3), two flags per copy on average, checked 1..20')
    for masks in [(0,0),(2,2),(7,3)]:
        print('Lengths 4,3 masks',masks,'K',chains((4,3),masks))
