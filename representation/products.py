"""Check a graph embedding and two-copy encodings directly at the guard interface."""
from itertools import combinations, product

def gadget(n,arcs):
    X={f'x{i}' for i in range(n)}
    T={f't{i}' for i in range(len(arcs))}
    E=X|T|{'p'}
    view={e:E for e in X|{'p'}}
    table={frozenset():X}
    for i in range(n):
        x=f'x{i}'
        table[frozenset([x])]={'p'}
        table[frozenset([x,'p'])]={f't{j}' for j,(u,v) in enumerate(arcs) if u==i}
    for j,(u,v) in enumerate(arcs):
        e=f't{j}'
        view[e]=E-{f'x{u}',f'x{v}'}
        table[frozenset([f'x{u}','p',e])]=set()
    for c,row in table.items():
        for e in row: assert e not in c and c|{e} in table
    return E,table,view

def conflict(data,c,d):
    E,T,V=data
    return any(c&V[e]==d&V[e] and ((e in T[c])!=(e in T[d])) for e in E-(c|d))

def check(n,arcs):
    data=gadget(n,arcs)
    _,T,_=data
    want={frozenset([frozenset(['p',f'x{i}']),frozenset(['p',f'x{j}'])]) for i,j in arcs}
    assert want=={frozenset([c,d]) for c,d in combinations(T,2) if conflict(data,c,d)}
    return data

def cycle():
    arcs=[(i,(i+1)%5) for i in range(5)]
    data=check(5,arcs)
    E,T,V=data
    blocks=[(0,0),(0,1),(1,0),(1,1),(2,2),(2,3),(3,2),(4,4)]
    def idx(c):
        return next((i for i in range(5) if c=={f'x{i}','p'}),0)
    def encode(c,d):
        return next(k for k,(i,j) in enumerate(blocks)
                    if (idx(c)-i)%5 in (0,2) and (idx(d)-j)%5 in (0,2))
    guard={}
    states=list(product(T,repeat=2))
    for s in states:
        color=encode(*s)
        for i,c in enumerate(s):
            for e in E-c:
                key=(color,i,e,c&V[e])
                assert guard.setdefault(key,e in T[c])==(e in T[c])
    # Full updater sees both pre-configurations and the event.
    root=(frozenset(),)*2
    reached={root}
    todo=[root]
    while todo:
        s=todo.pop()
        for i,c in enumerate(s):
            for e in E-c:
                if guard[encode(*s),i,e,c&V[e]]:
                    nxt=list(s)
                    nxt[i]=c|{e}
                    v=tuple(nxt)
                    assert v in states
                    if v not in reached:
                        reached.add(v)
                        todo.append(v)
    assert reached==set(states)
    print(len(states),'reachable pairs,',len(guard),'specified local guard entries,',
          len(set(encode(*s) for s in states)),'codes.')

if __name__=='__main__':
    total=0
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for b in product([0,1],repeat=len(pairs)):
            check(n,[p for p,keep in zip(pairs,b) if keep])
            total+=1
    print(total,'labeled graphs checked.')
    cycle()
