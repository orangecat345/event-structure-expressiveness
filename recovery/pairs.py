"""Independent finite check of the two-start obstructions by slice quotients."""
from itertools import product
from collections import Counter
from experiment import XWORDS, ZWORDS, next_word, TARGET, ANCHORS

AXIS={'X':XWORDS[:8],'Z':ZWORDS}
ORDER={'X':['','d','c','cb','ca','da','b','cab'],
       'Z':['','d','dc','da','db','b','dab','dbc']}


def tests(kind,w):
    for e in 'abcd':
        if e in w:continue
        if kind=='X' and not (e=='c' or (e=='d' and 'a' not in w)):continue
        yield e,next_word(kind,w,e) is not None


def norm(v):
    """Name a class by the first occurrence of one of its members."""
    return tuple(v.index(x) for x in v)


def local(kind,k):
    """Enumerate on two labelled roots, up to renaming used codes."""
    words=ORDER[kind]
    info={w:list(tests(kind,w)) for w in words}
    def visit(i,t,used,G,U):
        if i==2*len(words):
            yield norm(tuple(t[j,w] for j in (0,1) for w in AXIS[kind]))
            return
        j=i%2
        w=words[i//2]
        keys=[(t[j,w[:-1]],w[-1])] if w else []
        if w==TARGET[kind]:keys.append((t[j,w[0]+w[2]],w[1]))
        forced={U[key] for key in keys if key in U}
        if len(forced)>1:return
        if not w:forced.add(j)
        for q in sorted(forced) if forced else range(min(k,used+1)):
            if j and t[0,w]==q:continue
            if any(G.get((q,e),a)!=a for e,a in info[w]):continue
            yield from visit(i+1,t|{(j,w):q},max(used,q+1),
                G|{(q,e):a for e,a in info[w]},U|{key:q for key in keys})
    yield from visit(0,{},0,{},{})


def coarser(z,w):
    return all(w[i]==w[x] for i,x in enumerate(z))


def slices(kind,limit):
    l=2*len(ANCHORS[kind])+1
    F=list(local(kind,limit))
    assert min(len(set(t)) for t in F)==l and len(F)==len(set(F))
    minima={t for t in F if len(set(t))==l}
    middle=[t for t in F if len(set(t))==l+1] if limit==l+2 else []
    cases=[]
    for a in F:
        rank=len(set(a))
        if rank==l:q=[a]
        elif rank==l+1:
            # All ways of joining just one pair, tested against actual minima.
            q=[norm(tuple(i if x==j else x for x in a))
               for i in sorted(set(a)) for j in sorted(set(a)) if i<j]
            q=[t for t in q if t in minima]
        else:q=[t for t in sorted(minima) if coarser(a,t)]
        if not q:continue
        imgs=[a]+q
        if rank==l+2:imgs.extend(t for t in middle if coarser(a,t))
        # One root in each of two possibly distinct images can have the same
        # history partition only if their normalized rows agree.
        match=any(norm(x[:8])==norm(y[8:]) for x in imgs for y in imgs)
        overlap=bool(set(a[:8])&set(a[8:]))
        cases.append((a,q,match,overlap))
    stats=Counter((m,o) for _,_,m,o in cases)
    print(kind,'axis cap',limit,'partitions',len(F),'minimum',len(minima),
          'match/overlap',sorted(stats.items()))
    return cases


def compatible_pairs(A,B):
    # Group first so that we also count the excluded large classes.
    g=Counter((a[2],a[3]) for a in A)
    h=Counter((b[2],b[3]) for b in B)
    true_size=sum(v*w for (ma,oa),v in g.items() for (mb,ob),w in h.items()
                  if (not oa or mb) and (not ob or ma))
    count=0
    for i,a in enumerate(A):
        if not any((not a[3] or m) and (not o or a[2]) for m,o in h):continue
        for j,b in enumerate(B):
            if (a[3] and not b[2]) or (b[3] and not a[2]):continue
            count+=1
            if A is not B or i<=j:yield a,b
    assert count==true_size


def consistent(kind,a,b):
    """On both axes freeze the partner at empty and d. Close all equalities."""
    W=AXIS[kind]
    points=list(product(range(2),W,W))
    number={h:i for i,h in enumerate(points)}
    frozen={}
    links=[]
    for r,x,y in points:
        i=number[r,x,y]
        for j,s,t,axis in ((1,x,y,a),(2,y,x,b)):
            if t in ('','d'):
                q=axis[t=='d'][8*r+W.index(s)]
                key=j,t,q
                links.append((i,frozen.setdefault(key,i)))
    labels=list(range(len(points)))
    for i,j in links:
        p,q=labels[i],labels[j]
        if p==q:continue
        labels=[p if k==q else k for k in labels]
    # A merge can require merges at targets reached by common actions.
    # Recompute until there is no unprocessed equality.
    while True:
        updates={}
        new=[]
        for u in points:
            cls=labels[number[u]]
            for i in (1,2):
                for e in 'abcd':
                    out=next_word(kind,u[i],e)
                    if out not in W:continue
                    k=number[u[:i]+(out,)+u[i+1:]]
                    t=updates.setdefault((cls,i,e),k)
                    if labels[t]!=labels[k]:new.append((t,k))
        if not new:break
        for i,j in new:
            p,q=labels[i],labels[j]
            if p!=q:labels=[p if k==q else k for k in labels]
    sep={}
    answers={}
    for r,x,y in points:
        cls=labels[number[r,x,y]]
        if sep.setdefault((x,y,cls),r)!=r:return False
        for j,s,t,axis in ((1,x,y,a),(2,y,x,b)):
            for event,value in tests(kind,s):
                if answers.setdefault((j,cls,event),value)!=value:return False
            if t in ('','d'):
                q=axis[t=='d'][8*r+W.index(s)]
                if sep.setdefault((j,t,cls),q)!=q:return False
    return True


def verify():
    if not __debug__:raise RuntimeError('Enable assertions')
    x=slices('X',6)
    z=slices('Z',8)
    assert not list(compatible_pairs(x,z))
    print('XZ no compatible pair')
    for kind,axes in [('X',x),('Z',slices('Z',9))]:
        count=checks=0
        for A,B in compatible_pairs(axes,axes):
            count+=1
            # At rank 9 in ZZ a d slice must already have rank 7.
            if kind=='Z':assert len(set(A[0]))==len(set(B[0]))==9
            for v,w in product(A[1],B[1]):
                assert not consistent(kind,(A[0],v),(B[0],w))
                checks+=1
        print(kind*2,'axis pairs up to exchange',count,'closures rejected',checks)


if __name__=='__main__':verify()
