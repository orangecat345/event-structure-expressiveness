"""Audit the local tight rows and a concrete failure without saturation."""
from collections import Counter
from itertools import product
from pairs import AXIS,local,tests
from experiment import Experiment, next_word
from pattern import ROWS,X13


def one_axis():
    # Two retained starts, five or six local codes. In the latter case,
    # declare one extra code to be globally E, as in section 3.
    count=Counter()
    words=AXIS['X']
    for t in local('X',6):
        used=set(t)
        d=set(t[2::8])
        first=set(t[::8])
        outside=used-first-d
        records=[dict(zip(words,t[z:z+8])) for z in (0,8)]
        delta={}
        for row in records:
            for w,q in row.items():
                for a in 'abcd':
                    y=next_word('X',w,a)
                    if y in row:
                        assert delta.setdefault((q,a),row[y])==row[y]
        for u in outside:
            e=used-d-{u}
            # Only necessary conditions for an extra global E label.
            # We do not assume that every labelling extends to a larger table.
            if any(q in e and any(b!=dict(tests('X',''))[a]
                    for a,b in tests('X',w)) for row in records for w,q in row.items()):
                continue
            da={r['da'] for r in records}
            if any(delta.get((q,'b')) in da for q in e):continue
            p=delta.get((u,'a'))
            b=delta.get((u,'b'))
            q=delta.get((p,'b')) if b in d else b
            assert p!=q and {p,q}==set(t[7::8])
            left,right=sorted(records,key=lambda r:r['cb']!=u)
            assert left['cb']==u and right['cb'] in d
            assert left['cab']==p and right['cab']==q
            if right['ca'] in d:
                assert right['c']==u and p in d
                w='c'
            else:
                assert right['ca']==u and right['c'] in d and u in da
                w='ca'
            count[len(e),w]+=1
    assert {i for i,_ in count}=={2,3} and sum(v for (i,w),v in count.items() if i==2)==152
    print('tight local rows by empty-label count and Q witness',sorted(count.items()))


def budgets():
    # Allow a non-root code in E_A intersect E_B, and one-sided slack.
    for j in range(160):
        s=2*j+1
        k=2*s
        h=5*s
        cost=25*j+14
        t=j+1
        cases=set()
        for e,d in product(range(h,h+3),repeat=2):
            if h<=d<=e and 2*(cost-e-d)>=h:
                assert d==h and e<=h+1
                cases.add(e)
        assert cases=={h,h+1}
        for a,b,n in product(cases,cases,(k,k+1)):
            x=b-k-n  # U_A intersect E_B
            y=a-k-n  # U_B intersect E_A
            if min(x,y)<s:continue
            if min(x,y)==s:
                if x>y:a,b,x,y=b,a,y,x
                if y<2*t:continue
                assert (a,b,n)==(h+1,h,k)
                assert all(2*i!=s for i in range(s+1))
            else:
                assert (a,b,n)==(h+1,h+1,k)
                common=cost-a-h-x-s
                assert 2*common==s-1
    print('all slice slack branches checked for k=4j+2, j=0..159')


def control():
    table=dict(zip(ROWS,map(int,X13.split()),strict=True))
    test=Experiment('XX',table)
    tags=test.labels(frozenset())
    # When the second coordinate is d the first has two outside codes,
    # but there is just one root. A Q output is outside that slice.
    layer={q for (x,y),q in table.items() if y=='d'}
    outside={q for q in layer if (0,q) not in tags}
    assert outside=={37,41}
    x=41
    b=test.delta[x,0,'b']
    z=test.delta[test.delta[x,0,'a'],0,'b'] if tags.get((0,b))=='d' else b
    assert z==5 and z not in layer
    print('unsaturated negative control, Q(41)=5 outside the d slice')


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    one_axis()
    budgets()
    control()


if __name__=='__main__':verify()
