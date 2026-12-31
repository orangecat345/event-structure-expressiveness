"""A closed cover for two asynchronous copies at width 3.
No trace enumeration. Independently replay all enabled named moves at reset closure.
"""
from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from functools import lru_cache
import sys,json,hashlib
sys.path.insert(1,str(Path(__file__).resolve().parent.parent/'循环接口'))
import cyclic as C
from basis import need

def letter(a):
    return a if a<4 else 4+(a-4)//2

@lru_cache(None)
def single():
    """Fold only after reconstructing every reachable named cut and code pair."""
    f=C.compile_cover()
    names,tab,counts=C.structure(C.FULL)
    C.validate(C.FULL,0,0,False,f)
    Q=defaultdict(set)
    Q[0,0].add(f['start'])
    todo=[((0,0),f['start'])]
    for u,j in todo:
        for b,z in tab[u][2].items():
            t=f['table'][j]['next'][b]
            if t not in Q[z]:
                Q[z].add(t)
                todo.append((z,t))
    keys=sorted({(x,counts[y]) for x,y in tab})
    index={v:i for i,v in enumerate(keys)}
    pos={(x,y):index[x,counts[y]] for x,y in tab}
    outs={};paints={};moves={}
    for p,(t,h,ts) in tab.items():
        v=pos[p]
        need(outs.setdefault(v,(t,h))==(t,h),'folded outputs')
        need(paints.setdefault(v,Q[p])==Q[p],'name-dependent support')
        rel={}
        for a,z in ts.items():
            k=letter(a)
            need(rel.setdefault(k,pos[z])==pos[z],'not a type update')
        need(moves.setdefault(v,rel)==rel,'folded transition')
    blocks={i:tuple(sorted(v for v,g in paints.items()if i in g))
            for i in range(len(f['table']))}
    need(len(keys)==94 and len(blocks)==50 and
         {v:sorted(g)for v,g in paints.items()if len(g)>1}=={22:[10,16],58:[8,19]},'wrong fold')
    return keys,pos,outs,moves,blocks

# x,y are the unambiguous and the removable member of each special pair.
# Only the two S have a removable (split) member. The order in P follows P -> S.
S={16:(65,22),19:(47,58)}
P={17:(68,25),20:(50,61)}
SPEC={**P,**S}

def verify_roles():
    keys,_,_,T,B=single()
    for i,g in SPEC.items():
        need(sorted(g)==list(B[i]),'wrong pair')
    for i,g in P.items():
        need(tuple(T[x][6]for x in g)==S[i-1],'c transition')
    return {i:[keys[x] for x in g] for i,g in sorted(SPEC.items())}

def grid():
    B=single()[4]
    for i,j in product(B,repeat=2):
        if i in SPEC and j in SPEC:
            x,y=SPEC[i];u,v=SPEC[j]
            yield ((x,u),(x,v),(y,u))
            if i in P:yield ((y,u),(y,v))
            if j in P:yield ((x,v),(y,v))
        else:yield tuple(product(B[i],B[j]))

def erase_one():
    """A width-one table that also refines the 50-code table."""
    for i,g in single()[4].items():
        if i in P:
            for x in g:yield ((x,),)
        elif i in S:
            yield ((S[i][0],),)
        else:yield tuple((x,)for x in g)

def advance(z,i,u):return z[:i]+(u,)+z[i+1:]
def compile_table(G,q):
    """Construct one deterministic machine. Fixed tie break, no oracle on a step."""
    _,_,O,T,B=single()
    own=defaultdict(set)
    out=[];moves=[]
    for i,g in enumerate(G):
        obs={tuple(O[x] for x in z)for z in g}
        need(len(obs)==1,'output clash')
        out.append(next(iter(obs)))
        # The code must refine a Cartesian box of the reference 50-code cover.
        for h in range(q):
            need(any(all(z[h]in b for z in g)for b in B.values()),'refinement')
        for z in g:own[z].add(i)
    need(len(own)==94**q and len(set(G))==len(G),'incomplete cover')
    for g in G:
        targets={}
        for z in g:
            for h,x in enumerate(z):
                for a,u in T[x].items():
                    b=8*h+a
                    I=own[advance(z,h,u)]
                    if b not in targets:targets[b]=I.copy()
                    else:targets[b]&=I
                    need(targets[b],'no closed target')
        moves.append({a:min(t)for a,t in targets.items()})
    code=min(own[(0,)*q])
    return dict(start=code,moves=moves,out=out),own

def replay(f,own,q,named):
    _,pos,O,T,B=single()
    _,tab,_=C.structure(C.FULL)
    if named:
        pos1=pos
        ref=tab
        root=(0,0)
        act=letter
    else:
        pos1={x:x for x in O}
        ref={x:(*O[x],T[x])for x in O}
        root=0
        act=lambda a:a
    s=(root,)*q
    todo=[(s,f['start'])]
    seen=defaultdict(set)
    seen[s].add(f['start'])
    steps=0
    for z,k in todo:
        need(tuple(ref[v][:2]for v in z)==f['out'][k],'wrong output')
        for h,x in enumerate(z):
            for b,v in ref[x][2].items():
                n=f['moves'][k].get(8*h+act(b))
                need(type(n)is int,'missing update')
                y=advance(z,h,v)
                steps+=1
                if n not in seen[y]:
                    seen[y].add(n)
                    todo.append((y,n))
    need(len(seen)==len(ref)**q and len({k for _,k in todo})==len(f['out']),'unreached')
    for z,g in seen.items():
        need(g==own[tuple(pos1[x]for x in z)],'predicted vs reached')
    freq=Counter(map(len,seen.values()))
    return dict(cuts=len(seen),pairs=len(todo),actions=steps,width=max(freq),distribution=dict(freq))

def digest(obj):return hashlib.sha256(json.dumps(obj,sort_keys=True).encode('ascii')).hexdigest()
def build(q,named=True):
    need(q in (1,2),'q')
    G=list(grid()if q==2 else erase_one())
    f,own=compile_table(G,q)
    result=dict(states=len(G),machine_hash=digest(f),folded=replay(f,own,q,False))
    if named:result['named']=replay(f,own,q,True)
    return result

def audit(named=True):
    roles=verify_roles()
    E,D=build(1,named),build(2,named)
    need(E['states']==52 and E['folded']['width']==1,'refined partition')
    need(D['states']==2516 and D['folded']['distribution']=={1:8444,2:388,3:4},'pair')
    if named:
        need(D['named']['distribution']=={1:264**2-112,2:2*264*8+112,3:8**2},'physical pair')
        need(E['named']['width']==1,'named partition')
    b=C.powers_report(3)[-1]['erased']['states'][0]
    u=E['states']*D['states']
    need(u==130832<=2**17<b==133249,'triple budget')
    return dict(roles=roles,erased=E,joint=D,
                triple=dict(states=u,spare=2**17-u,previous_width=4,width=[2,3],width_one_minimum_bound=b))

if __name__=='__main__':print(json.dumps(audit(),indent=2))
