"""Cost-only synchronous tests. The subject is tagged with its read interface.
All extra tester events are blind. The marker bits below are *events* whose
guards must be implemented just like the original public guards.
"""
from dataclasses import dataclass
from itertools import combinations
from functools import lru_cache
from probes import words,diamonds,alphabet,project,validate,read_mark


@dataclass(frozen=True,order=True)
class Distinction:
    side: str
    event: str
    left: str
    right: str


@dataclass(frozen=True)
class View:
    """A fixed set of local flag reads. E.g. ('Gba','Ubc')."""
    wires: frozenset=frozenset()

    def key(self,side,e,w):
        return ''.join(sorted(x for x in w if side+e+x in self.wires))

    def separates(self,row):
        return self.key(row.side,row.event,row.left)!=self.key(row.side,row.event,row.right)

    def profile(self,rows):
        return frozenset(d for d in rows if self.separates(d))


def relevant(E,L):
    """Orient the left history of a guard probe so the event is legal there."""
    for e in sorted(E):
        fresh=sorted(w for w in L if e not in w)
        for x,y in combinations(fresh,2):
            a,b=x+e in L,y+e in L
            if a or b:yield Distinction('G',e,x if a else y,y if a else x)
            if a and b:yield Distinction('U',e,x,y)


def newletters(E,n):
    """Private code points are merely names of pairwise distinct occurrences."""
    out=[]
    i=0xe000
    while len(out)<n:
        if chr(i) not in E:out.append(chr(i))
        i+=1
    return ''.join(out)


@dataclass
class Tester:
    E: str
    base: frozenset
    marks: frozenset
    tag: dict

    def __post_init__(self):
        validate(self.base,self.marks)
        assert self.tag.keys()==self.base and min(self.tag.values())>=0
        self.letters=alphabet(self.base)
        self.bits=newletters(self.E+self.letters,max(self.tag.values()).bit_length())

    def materialize(self,limit=50000):
        """Explicit passive events, used only to cross-check tiny instances."""
        L={''}
        todo=['']
        while todo:
            h=todo.pop()
            w=project(h,self.letters)
            acts=[a for a in self.letters if w+a in self.base]
            acts.extend(x for j,x in enumerate(self.bits) if x not in h and self.tag[w]>>j&1)
            for a in acts:
                L.add(h+a)
                todo.append(h+a)
            if len(L)>limit:raise RuntimeError('Use the reduced passive-event test.')
        D={(h,a,b) for h in L for x,a,b in self.marks if project(h,self.letters)==x}
        return frozenset(L),frozenset(D)


def taggroups(base,same=()):
    rep={w:w for w in base}
    for group in same:
        assert set(group)<=set(base)
        for w in group:rep[w]=group[0]
    ids={x:i for i,x in enumerate(sorted(set(rep.values())))}
    return {w:ids[rep[w]] for w in base}


def trace_test(E,w):
    L=words([w])
    return Tester(E,L,frozenset(),taggroups(L))


def diamond_test(E,h,a,b):
    """Two reference paths and a square. Only one tester square is marked."""
    assert a<b and a not in h and b not in h
    p,q,r=newletters(E,3)
    L=words([h+r+a+b,h+r+b+a,h+p+a+b+r,h+q+b+a])
    same=[(h+p+a,h+r+a),(h+q+b,h+r+b),
          (h+p+a+b,h+p+a+b+r,h+q+b+a,h+r+a+b,h+r+b+a)]
    tag=taggroups(L,same)
    assert len(set(tag.values()))==len(h)+7
    return Tester(E,L,frozenset([(h+r,a,b)]),tag)


def read_test(E,rows):
    """One shared purchase for the whole deterministic choice, no reset per branch."""
    prefixes=newletters(E,2*len(rows))
    branches=['']
    same=[]
    for i,row in enumerate(rows):
        assert row.event in E and row.side in ('G','U')
        left=prefixes[2*i]+row.left
        right=prefixes[2*i+1]+row.right
        assert row.event not in left+right
        branches.extend((left+row.event,right+(row.event if row.side=='U' else '')))
        same.append((left,right))
    L=words(branches)
    tag=taggroups(L,same)
    assert len(set(tag.values()))==len(L)-len(rows)
    return Tester(E,L,frozenset(),tag)


def compose(source,test):
    X,S=source
    E=test.E
    L=frozenset(w for w in test.base if project(w,E) in X)
    D=frozenset((w,a,b) for w,a,b in test.marks if w in L and read_mark(S,project(w,E),a,b,E))
    assert D<=diamonds(L)
    return L,D


def solve(E,L,D,tags,view):
    """Exact coloring reduced to the base words. For each tag use a fresh palette.
    Splits within each palette use restricted growth order. At most one successor
    code may be assigned to an update key. No tag-cost formula is assumed.
    """
    order=sorted(L,key=lambda w:(len(w),w))
    letters=alphabet(L)
    allowed={w:{a for a in letters if w+a in L} for w in L}
    projected={w:project(w,E) for w in L}
    equal={}
    for h,a,b in D:equal.setdefault(h+b+a,[]).append(h+a+b)
    groupcount=len(set(tags.values()))
    # The budget limits the number of palette refinements.
    def visit(i,z,palette,left,guards,updates):
        if i==len(order):return z
        w=order[i]
        tag=tags[w]
        used=palette.get(tag,0)
        key=None
        forced={z[v] for v in equal.get(w,())}
        if w:
            a=w[-1]
            key=(z[w[:-1]],a,view.key('U',a,projected[w[:-1]]))
            if key in updates:forced.add(updates[key])
        if len(forced)>1:return None
        for choice in range(used+1):
            extra=int(used>0 and choice==used)
            if extra>left:continue
            q=tag,choice
            if forced and q not in forced:continue
            row={(q,e,view.key('G',e,projected[w])):e in allowed[w] for e in letters if e not in w}
            if any(guards.get(k,v)!=v for k,v in row.items()):continue
            nxt=visit(i+1,z|{w:q},palette|{tag:max(used,choice+1)},left-extra,guards|row,
                      updates|({key:q} if w else {}))
            if nxt is not None:return nxt
        return None
    for extra in range(len(L)-groupcount+1):
        z=visit(0,{},{},extra,{},{})
        if z is not None:
            assert len(set(z.values()))==groupcount+extra
            return z
    raise AssertionError('No realization')


def verify(E,L,D,z,view):
    """Independent pair comparison on full words, no palette restrictions."""
    assert z.keys()==L
    letters=set(alphabet(L))
    bycode={}
    for h,c in z.items():bycode.setdefault(c,[]).append(h)
    for block in bycode.values():
        for h,k in combinations(block,2):
            for a in letters-set(h+k):
                x,y=project(h,E),project(k,E)
                if view.key('G',a,x)==view.key('G',a,y):
                    assert (h+a in L)==(k+a in L)
                if h+a in L and k+a in L and view.key('U',a,x)==view.key('U',a,y):
                    assert z[h+a]==z[k+a]
    assert all(z[h+a+b]==z[h+b+a] for h,a,b in D)


def measure(source,test,view=View(),explicit=False):
    L,D=compose(source,test)
    tags={w:test.tag[w] for w in L}
    z=solve(test.E,L,D,tags,view)
    verify(test.E,L,D,z,view)
    if explicit:
        from probes import sync
        full=sync(test.E,source,test.materialize())
        u={h:z[project(h,test.letters)] for h in full[0]}
        verify(test.E,*full,u,view)
        assert set(u.values())==set(z.values())
    return len(set(z.values()))


def recover(E,ask):
    """Uses only a scalar strict cost per synchronized experiment."""
    L={''}
    todo=['']
    while todo:
        h=todo.pop()
        for a in E:
            if a in h:continue
            if ask(trace_test(E,h+a))>len(h)+1:
                todo.append(h+a)
                L.add(h+a)
    D=frozenset((h,a,b) for h,a,b in diamonds(L)
                if ask(diamond_test(E,h,a,b))>len(h)+8)
    enabled=set()
    for d in relevant(E,L):
        probe=read_test(E,[d])
        if ask(probe)==len(probe.base)-1:enabled.add(d)
    return frozenset(L),D,frozenset(enabled)
