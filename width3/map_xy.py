"""Finite obligations of the contextual simulation X <= Y (blind updates)."""
from product import L, ACTIONS

Y={w[:i] for w in ('abc','acb','bca') for i in range(len(w)+1)}
IMAGE=dict(a='c',b='b',c='a',d='b')


def project(h):
    return ''.join(IMAGE[e] for e in h)


def check():
    assert {project(h) for h in L}==Y
    assert project('cab')=='acb' and project('cba')=='abc'
    ab={}
    for h in L:
        y=project(h)
        for e in ACTIONS:
            if e in h:continue
            yes=h+e in L
            if e=='c':
                assert 'a' not in y and yes==(y+'a' in Y)
            if e=='d':
                if 'a' in h:assert not yes
                else:assert 'c' not in y and yes==(y+'c' not in Y)
            if e in 'ab':
                assert ab.setdefault((e,frozenset(h)),yes)==yes
            if yes:assert project(h+e)==y+IMAGE[e] in Y
    # Product upper bounds for Y. All its guards are blind.
    tables=[{'a':[1,1], 'b':[1,1], 'c':[0,0]},
            {'a':[1,1,2], 'b':[1,1,2], 'c':[2,2,2]}]
    for k,table in enumerate(tables,2):
        codes={}
        guards={}
        for h in Y:
            q=0
            for e in h:q=table[e][q]
            codes[h]=q
            for e in 'abc':
                if e in h:continue
                assert guards.setdefault((e,q),h+e in Y)==(h+e in Y)
        assert set(codes.values())==set(range(k))
        assert (codes['abc']==codes['acb'])==(k==3)
    print('X to Y legal projection and fresh-query simulation, both Y controllers OK')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check()
