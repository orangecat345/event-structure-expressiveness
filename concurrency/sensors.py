"""Independent enumeration of control codes on the four-event language."""
from itertools import product
from square import GLOBAL

def valid(view, code, small):
    guards, updates = {}, {}
    masks = dict(a='bc', b='d', c='', d='a') if small else dict(a='abcd', b='abcd', c='', d='a')
    for h in GLOBAL:
        for e in set('abcd') - set(h):
            key = code[h], e, frozenset(h).intersection(masks[e])
            allowed = h+e in code
            if guards.setdefault(key, allowed) != allowed:
                return False
            if allowed:
                k = code[h], e, view(e,h)
                if updates.setdefault(k,code[h+e]) != code[h+e]:
                    return False
    return True

def predicted(f):
    return (f('a','cb') != f('a','d') or f('b','ca') != f('b','') or
            (f('a','c') != f('a','d') and f('b','ca') != f('b','c')))

def shapes(f):
    def ids(e,H):
        seen = {}
        return tuple(seen.setdefault(f(e,h),len(seen)) for h in H)
    return ids('a',('d','c','cb')),ids('b',('','c','ca')),ids('c',('','da'))

def main():
    parts = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
    table = {}
    for a,b,c in product(parts,parts,[(0,0),(0,1)]):
        rows={'a':dict(zip(('d','c','cb'),a)), 'b':dict(zip(('','c','ca'),b)),
              'c':dict(zip(('','da'),c)), 'd':{'':0}}
        view=lambda e,h:rows[e][h]
        answers=[]
        for small in (False,True):
            good=[]
            # Fix the empty code to zero. Enumerate all other codes.
            for bits in product((0,1),repeat=len(GLOBAL)-1):
                z=dict(zip(GLOBAL,(0,)+bits))
                if valid(view,z,small):
                    good.append(z['cab']==z['cba'])
            assert good
            answers.append(any(good))
        assert answers[0]==answers[1]==predicted(view)
        table[shapes(view)]=answers[0]
    assert len(table)==50 and sum(table.values())==44
    print('Repairable observation partitions',sum(table.values()),'of',len(table),'for both guard interfaces')
    wires=[(x,y) for x in 'abcd' for y in 'abcd' if x!=y]
    singles=[]; count=0
    for bits in product((False,True),repeat=len(wires)):
        selected={p for p,b in zip(wires,bits) if b}
        f=lambda e,h:frozenset(x for x in h if (x,e) in selected)
        ok=table[shapes(f)]
        assert ok==predicted(f)
        if ok and len(selected)==1:singles.extend(selected)
        count+=ok
    assert set(singles)=={('b','a'),('c','a'),('d','a'),('a','b'),('c','b')}
    assert count==3968
    print('Repairable raw masks',count,'of 4096. Successful single reads (flag, updater)',sorted(singles))
    # Only the pair of these Boolean questions can repair the diamond.
    for a,b in product((False,True),repeat=2):
        f=lambda e,h:(e=='a' and a and h=='c') or (e=='b' and b and h=='c')
        assert table[shapes(f)]==(a and b)
    print('Joint Boolean observation witness verified')

if __name__=='__main__':
    main()
