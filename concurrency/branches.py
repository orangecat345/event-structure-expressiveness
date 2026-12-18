"""Blind shared updates on a tagged choice of X and q copies of a five-cycle."""
from itertools import combinations, product
from collections import defaultdict
from width import solve, words

RECT = ((0,0),(0,1),(1,0),(1,1),(2,2),(2,3),(3,2),(4,4))
LOCAL = ('', 'b', 'c', 'd', 'da', 'dac', 'cb', 'ca', 'cab', 'cba')
ROOT = (-1, 0)


def patterns(n):
    for a in product(range(n), repeat=n):
        if all(x <= 1+max(a[:i], default=-1) for i,x in enumerate(a)):
            yield a


def cycle_color(i,j):
    return next(k for k,(x,y) in enumerate(RECT)
                if (i-x)%5 in (0,2) and (j-y)%5 in (0,2))


def cycle_check():
    edges = [(i,(i+1)%5) for i in range(5)]
    hist = defaultdict(int)
    for a in patterns(5):
        if any(a[i]==a[j] for i,j in edges):
            continue
        k = len(set(a))
        hist[k] += 1
        quotient = {frozenset((a[i],a[j])) for i,j in edges}
        assert k==5 or any(all(frozenset(e) in quotient for e in combinations(t,2))
                           for t in combinations(range(k),3))
    assert dict(hist)=={3:5,4:5,5:1}
    for i,j,v,w in product(range(5), repeat=4):
        if (i-v)%5 in (1,4) or (j-w)%5 in (1,4):
            assert cycle_color(i,j)!=cycle_color(v,w)
    print('C5 proper partitions by size', sorted(hist.items()), '8 rectangles checked')


def boundary():
    # Two outer binary slices. The labels name entries into the shared X,X
    # sector, for (left first, digit 0/1), then (right first, digit 0/1).
    assert words==('', 'b', 'd', 'c', 'da', 'ca', 'cb', 'cab')
    digits=((0,),(1,),(1,),(1,),(0,),(0,),(1,),(0,1))
    total=cases=0
    for labs in patterns(4):
        seeds=[(h*8 if i==0 else h, labs[2*i+d])
               for i in (0,1) for h,ds in enumerate(digits) for d in ds]
        possible,nodes,_=solve(2,6,3,seeds)
        assert not possible, labs
        cases+=1
        total+=nodes
    assert cases==15
    print('No width <= 3 with two binary entrances and six interior codes',
          cases, 'partitions', total, 'nodes')


def spec(q):
    # Bit masks encode local occurrence sets. All allowed test events are
    # one-shot and commute with subsequent legal events.
    selectors=['s']+['v%d_%d'%(g,i) for g in range(1,q+1) for i in range(5)]
    names=selectors+list('abcd')+['t%d'%g for g in range(q+1)]+[
        'r%d_%d'%(g,i) for g in range(1,q+1) for i in range(5)]
    bits={e:1<<j for j,e in enumerate(names)}
    smask=sum(bits[e] for e in selectors)
    views={e:smask for e in selectors}
    views.update(a=smask+sum(bits[e] for e in 'abcd'),
                 b=smask+sum(bits[e] for e in 'abcd'),c=smask,d=smask+bits['a'])
    for g in range(q+1):
        views['t%d'%g]=0
        if g:
            for i in range(5):
                views['r%d_%d'%(g,i)]=smask ^ bits['v%d_%d'%(g,i)] ^ bits['v%d_%d'%(g,(i+1)%5)]
    table={0:set(selectors)}
    for h in LOCAL:
        for tag in (0,1):
            mask=bits['s']+sum(bits[c] for c in h)+tag*bits['t0']
            row={a for a in 'abcd' if h+a in LOCAL}
            if not tag: row.add('t0')
            assert table.setdefault(mask,row)==row
    for g in range(1,q+1):
        for i in range(5):
            ts=['t%d'%g,'r%d_%d'%(g,i)]
            for x,y in product(range(2),repeat=2):
                mask=bits['v%d_%d'%(g,i)]+x*bits[ts[0]]+y*bits[ts[1]]
                table[mask]={t for t in ts if not mask&bits[t]}
    assert len(table)==19+20*q
    return bits,views,table


def digit(v):
    return v%2 if v<4 else 2


def tariff(p,q,permit):
    # permit[i] means the other side can read the bit of side i.
    penalty=2*p*(1-permit[0])+2*q*(1-permit[1])
    return max(0,p*q-penalty)


def update(code,side,e,w,permit,joint,bit):
    # The caller supplies just one Boolean to a permitted vertex event.
    if e[0] in 'tr': return code
    assert code[0]!='pair'
    (g,d),(h,j)=code[side],code[1-side]
    if e=='s':
        g,d=0,0
        if joint and h>0 and not permit[1-side]: j=digit(j)
    elif e.startswith('v'):
        g,d=map(int,e[1:].split('_'))
        if joint and h>0:
            if permit[1-side]:
                j=(4 if j==2 else j+2*bit)
            return ('pair',g,h,cycle_color(d,j)) if not side else ('pair',h,g,cycle_color(j,d))
        if not joint or h==0 or permit[side]: d=digit(d)
        if h==0 and w==2: j=min(j,1)
    else:
        assert g==0
        three=w==1 or (w==2 and side==0 and h<=0)
        if e=='a': d=int(three and d==2)
        elif e=='b': d=1+int(three and d==1)
        else: d=1
    return ((g,d),(h,j)) if not side else ((h,j),(g,d))


def check(p,q,w,permit):
    models=[spec(p),spec(q)]
    flags=[sum(mask for e,mask in bits.items() if e.startswith('v') and
               int(e.split('_')[1]) in (2,3)) for bits,_,_ in models]
    gain=tariff(p,q,permit)
    cost=(3*p+3)*(3*q+3)-gain
    if w==1: cost=(3*p+4)*(3*q+4)-gain
    if w==2: cost+=3
    todo=[((0,0),(ROOT,ROOT))]
    seen=defaultdict(set)
    # For every code and side, remember which local masks have already
    # supplied guard obligations. Different masks with the same view must agree.
    checked=set()
    answers={}
    while todo:
        state,code=todo.pop()
        if code in seen[state]: continue
        seen[state].add(code)
        assert len(seen[state])<=w
        for i,(bits,views,table) in enumerate(models):
            m=state[i]
            row=table[m]
            if (code,i,m) not in checked:
                checked.add((code,i,m))
                for e,b in bits.items():
                    if not (b&m):
                        key=code,i,e,m&views[e]
                        assert answers.setdefault(key,e in row)==(e in row),key
            for e in row:
                nxt=list(state)
                nxt[i]|=bits[e]
                bit=bool(permit[1-i] and e.startswith('v') and state[1-i]&flags[1-i])
                todo.append((tuple(nxt),update(code,i,e,w,permit,gain>0,bit)))
    count=len({c for codes in seen.values() for c in codes})
    assert count==cost and max(map(len,seen.values()))==w
    assert len(seen)==len(models[0][2])*len(models[1][2])
    return count,len(seen)


if __name__=='__main__':
    cycle_check()
    boundary()
    for p,q in [(0,0),(1,1),(3,6),(4,4),(5,5),(3,7)]:
        for permit in product((0,1),repeat=2):
            runs=[check(p,q,w,permit) for w in (4,2,1)]
            print('branches',p,q,'reads',permit,'width 4/2/1 budgets',
                  [a for a,_ in runs],'swap classes',runs[0][1])
