"""Small base for the 8% separation. No coordinate quotient.
Every subset of the OR candidates is considered implicitly by a tree on
the first missing distinction. Success at <=26 must have two disjoint triples.
"""
from itertools import combinations
from collections import Counter
def require(x,*a):
    if not x:raise ValueError(*a)
def bits(x):
    while x:
        u=x&-x
        x^=u
        yield u.bit_length()-1
def spaces(n,w):
    # Store each row space as the set of all sums of rows, never as a basis.
    menu={frozenset([0])}
    for r in range(1,1<<n):
        if r.bit_count()>w:continue
        menu.update([v|frozenset(x^r for x in v)for v in menu if r not in v])
    return menu
def families(n,w,cap,mode='fresh'):
    total=Counter();report=Counter()
    L=1<<n;full=L-1
    rows=[h for h in range(L)if 2<=h.bit_count()<=w]
    zero={h:sum(1<<s for s in range(L)if s&h==h)for h in rows}
    options={s:sum(1<<h for h in rows if h&s==h)for s in range(L)}
    # If an OR is redundant for feasibility, deleting it only decreases
    # K. A minimal valid subfamily suffices for the base.
    for plane in spaces(n,w):
        total['spaces']+=1
        if len(plane)>cap:continue
        if any(all(not m&(1<<i)for m in plane)for i in range(n)):continue
        total['kept']+=1
        ker=[s for s in range(L)if all((m&s).bit_count()%2==0 for m in plane)]
        fibres=set()
        for i in range(L):fibres.add(sum(1<<(s^i)for s in ker))
        require(len(fibres)==len(plane))
        if mode=='fresh':
            ob={options[s|1<<i]for s in ker[1:]for i in bits(s^full)}
        else:ob={options[s]for s in ker[1:]}
        todo=sorted(ob,key=lambda t:(t.bit_count(),t))
        def dfs(active,pile,used):
            total['nodes']+=1
            if not active:
                total['wins']+=1
                report[(len(pile),tuple(sorted(h.bit_count()for h in used)))]+=1
                if n==6:
                    require(len(pile)==25 and len(used)==2 and all(h.bit_count()==3 for h in used))
                    require(used[0]^used[1]==full)
                    require(all(all((m&h).bit_count()%2==0 for m in plane)for h in used))
                if n==5:
                    require(len(pile)==14)
                return
            if len(pile)==cap:return
            x=active[0]
            for h in bits(x):
                a=zero[h]
                q=[r for g in pile for r in (g&a,g&~a)if r]
                require(len(q)>len(pile),'missing OR does not split')
                if len(q)<=cap:dfs([z for z in active if not z>>h&1],q,used+[h])
        dfs(todo,fibres,[])
    return dict(**total,counts=[[k,list(s),v]for (k,s),v in sorted(report.items())])
if __name__=='__main__':
    for n,k in [(5,14),(6,26)]:print(n,families(n,3,k))
