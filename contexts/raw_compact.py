"""Explicit four-corner diagrams with no computed guard bit."""
from itertools import combinations,product
from compact import DATA,compact,match,expand,verify_local,insert

CERT={
 'Y':[
    (((0,3),(1,4)), '01234','56701','3489a','bca34'),
    (((1,2),(3,4)), '3489a','de429','f88aa','f88aa'),
    (((2,4),), 'gha74','f88aa','de429','01234'),
    (((3,2),), 'gha74','56701','f88aa','bca34')],
 'Z':[
    (((0,3),(1,7)), '01234556','71809aa1','3691baac','d5234556'),
    (((0,7),), '3691baac','e5462553','c6bc4a56','fa91baac'),
    (((1,3),), '3691baac','e5462553','71809aa1','fa91baac'),
    (((1,5),), 'ga234556','fa91baac','d5234556','e5462553'),
    (((1,6),), 'ga234556','71809aa1','e5462553','e5462553'),
    (((2,4),(3,7),(5,6)), 'c6bc4a56','fa91baac','e5462553','d5234556')]
}


def linear(k,L):
    H,_=compact(k)
    w,b,p,_=DATA[k]
    cols=[]
    for i,r in product(reversed(range(L)),range(2)):
        row={}
        for j,h in enumerate(w):
            insert(row,H[h],(int(b[r][j]),int(p[r][j])+i))
        assert len(set(row.values()))==len(row)
        cols.append(row)
    return H,cols


def certificate(k,L):
    H,cols=linear(k,L)
    root={i:('r',i) for i in set(H.values())}
    cert={frozenset(r):[dict(enumerate(int(ch,36) for ch in word)) for word in rows]
          for r,*rows in CERT[k]}
    cert[frozenset()]=next(iter(cert.values()))
    verify_local(k,[expand(k,H,v) for v in [root]+cols+[a for t in cert.values() for a in t]])
    costs=tuple(len({q for a in group for q in a.values()})
                for group in ([root],cols,[u for t in cert.values() for u in t]))
    assert costs==((5,5*L+4,18) if k=='Y' else (8,7*L+9,17))
    occurred=set()
    for i,j in combinations(range(2*L),2):
        R=match(cols[i],cols[j])
        occurred.add(R)
        U,V,W,T=cert[R]
        assert not set(V.values())&(set(T.values())|set(cols[j].values()))
        # Replay the choices under the common pair of gates. The tag c
        # is visible to b alone. Also include the possibility of a first choice.
        G,D={},{}
        for src,name,after,bit in (
              (root,'a',cols[i],0),(root,'b',cols[j],0),
              (root,'c',cols[i],0),(root,'e',cols[j],0),
              (cols[i],'e',U,0),(cols[j],'e',V,0),
              (cols[i],'a',W,0),(cols[j],'a',U,0),
              (cols[i],'c',W,0),(cols[j],'c',T,0),
              (cols[i],'b',T,1),(cols[j],'b',V,0)):
            for h in root:insert(D,(src[h],name,bit),after[h])
        for group,b,p in ((root,0,0),(cols[i],0,0),(cols[j],0,0),
                          (cols[j],1,0),(U,0,0),(V,1,1),(W,0,0),(T,1,0)):
            for q in group.values():
                insert(G,(q,'p',b),p)
                insert(G,(q,'h'),int(group is root))
    assert occurred==cert.keys()
    return costs


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for k,L in (('Y',25),('Z',31)):
        costs=certificate(k,L)
        m=3 if k=='Y' else 4
        assert sum(costs)==(2*L+1)*m-1
        print('raw',k,'columns',2*L,'pairs',L*(2*L-1),'costs',costs,
              'combined',sum(costs),'separate',(2*L+1)*m)


if __name__=='__main__':check()
