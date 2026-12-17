"""Independent lower-bound search by forced congruence and distinguishing queries.
All local words kept, the only downstream equalities are imposed by the diamonds.
"""
from itertools import product
from square import solve

def check(n,limit,glob=False):
    local=['','b','c','ba','cb','ca','cba','cab','bac']
    if glob:local=["","b","c","d","da","ca","cb","cab","cba","dac"]
    words=list(product(local,repeat=n))
    N=len(words)
    transitions=[]
    for p in words:
        row={}
        for i,h in enumerate(p):
            for a in set('abcd' if glob else 'abc')-set(h):
                child=p[:i]+(h+a,)+p[i+1:]
                row[i,a]=words.index(child) if child in words else -1
        transitions.append(row)
    def join(c,eqs):
        c=list(c)
        while eqs:
            x,y=eqs.pop()
            if c[x]==c[y]:continue
            x,y=sorted((c[x],c[y]))
            for i in range(N):
                if c[i]!=x:continue
                for j in range(N):
                    if c[j]!=y:continue
                    for a in transitions[i].keys() & transitions[j].keys():
                        u,v=transitions[i][a],transitions[j][a]
                        if (u==-1)!=(v==-1):
                            t,e=a
                            if not glob or e=='c' or (e=='d' and ('a' in words[i][t])==('a' in words[j][t])):return None
                            if e in 'ab' and set(words[i][t])==set(words[j][t]):return None
                        if u!=-1 and v!=-1:eqs.append((u,v))
            c=[x if z==y else z for z in c]
        return tuple(c)
    def search(c,distinct):
        # distinct contains mutually separated equivalence classes
        if len(distinct)>limit:return False
        rest=set(c)-set(distinct)
        if not rest:return True
        best=None
        for i in sorted(rest):
            opts=[]
            for j in distinct:
                d=join(c,[(i,j)])
                if d is not None and len({d[a] for a in distinct})==len(distinct):
                    opts.append(d)
            if best is None or len(opts)<len(best[1]):best=(i,opts)
            if not opts:break
        i,opts=best
        for d in opts:
            if search(d,[d[a] for a in distinct]):return True
        return search(c,distinct+[i])
    eqs=[(i,words.index(tuple('cab' if h=='cba' else h for h in p))) for i,p in enumerate(words)]
    c=join(range(N),eqs)
    return search(c,[i for i,p in enumerate(words) if set(p)<=set(['','b'])])

if __name__=='__main__':
    for glob in (False,True):
        for n in (1,2):
            k=3**n
            assert not check(n,k-1,glob)
            assert solve(n,k-1,glob)[0] is None
            assert solve(n,k,glob)[0] is not None
            print('global' if glob else 'local',n,'min',k,'by two algorithms')
