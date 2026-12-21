"""Blind minimum by exact colouring, including obligations on disabled fresh events."""
from itertools import combinations


def multistart(k):
    """Z, two starts on seven codes, plus one four-code block for odd k."""
    from translate import words
    L=words(['b','dab','dba','dbc','dc'])
    pair={'':[0,1],'b':[6,4],'d':[2,3],'da':[0,6],'db':[3,2],
          'dc':[4,5],'dbc':[5,4],'dab':[6,0],'dba':[6,0]}
    single={'':[0],'b':[1],'d':[2],'da':[0],'db':[3],
            'dc':[1],'dab':[1],'dba':[1],'dbc':[0]}
    codes={h:[] for h in L}
    for j,block in enumerate([pair]*(k//2)+[single]*(k%2)):
        for h in L:codes[h].extend(7*j+x for x in block[h])
    answers,updates={},{}
    for h,row in codes.items():
        assert len(set(row))==len(row)==k
        for i,z in enumerate(row):
            for a in set('abcd')-set(h):
                assert answers.setdefault((z,a),h+a in L)==(h+a in L)
                if h+a in L:
                    assert updates.setdefault((z,a),codes[h+a][i])==codes[h+a][i]
    assert codes['dab']==codes['dba']
    assert set().union(*map(set,codes.values()))==set(range((7*k+1)//2))
    return codes


def realise(L,D,k):
    E=sorted(set(''.join(L)))
    order=sorted(L,key=lambda w:(len(w),w))
    equal={}
    for w,a,b in D:
        # Deterministic updates also merge all common continuations.
        equal.setdefault(w+b+a,[]).append(w+a+b)
    def visit(i,z,used,g,u):
        if i==len(order):return z
        w=order[i]
        key=(z[w[:-1]],w[-1]) if w else None
        forced={z[v] for v in equal.get(w,())}
        if key in u:forced.add(u[key])
        if len(forced)>1:return None
        for q in forced or range(min(used+1,k)):
            answers={(q,a):w+a in L for a in E if a not in w}
            if any(g.get(t,b)!=b for t,b in answers.items()):continue
            res=visit(i+1,z|{w:q},max(used,q+1),g|answers,u|({key:q} if w else {}))
            if res is not None:return res
        return None
    return visit(0,{},0,{},{})


def optimum(L,D):
    for k in range(1,len(L)+1):
        z=realise(L,D,k)
        if z is None:continue
        assert len(set(z.values()))==k
        for x,y in combinations(L,2):
            if z[x]!=z[y]:continue
            for a in set(''.join(L))-set(x+y):
                assert (x+a in L)==(y+a in L)
                if x+a in L:assert z[x+a]==z[y+a]
        assert all(z[w+a+b]==z[w+b+a] for w,a,b in D)
        return k,z
    raise AssertionError
