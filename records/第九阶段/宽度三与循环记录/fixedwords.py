"""Messages from a single tuple of local logs. Uses actual return identities.

The price proof reduces equality to finite corner tables. Generate all tied
candidates including the boundary, synthesize 24 schedules and replay their
named local words independently on the delivered controllers.
"""
from collections import Counter
from itertools import product,permutations
from functools import lru_cache
from pathlib import Path
import tempfile,json
from reference import HERE,demand
from anchors import LINKS,PARENT,ROUTE,SKELETON
from corner import route,physical,execute,distinct
from prices import residual
from cube import edges,bits,profile_cost
from crossings import neutrals
from grids import EXTRA,PROFILES
from controller import compile_cpp,choose,replay,Machine
from shuffles import PUBLISH,run

def ties(w):
    rate=22 if w in (5,6)else 26
    sample=[]
    data=residual(8-w,EXTRA[w]+1,rate,sample)
    tables=[]
    for v,m in sample:
        if any(edges(bits(t))for t in m):continue
        if v+(neutrals(m)if rate==22 else 0)>EXTRA[w]:continue
        demand(v==EXTRA[w]==profile_cost(m) and not neutrals(m),'incomplete bill')
        tables.append(tuple(map(tuple,m)))
    demand(len(set(tables))==len(tables)=={4:2,5:162,6:240,7:1}[w],'wrong count')
    return data,len(sample),tables

# Bit masks are ordered X=4, Y=2, Z=1.
AX=(4,2,1)
ORDERS=tuple(permutations(AX))
PERMS=[[sum(b for a,b in zip(AX,p)if a&i)for i in range(8)] for p in ORDERS]
def canon(m):
    return min(tuple(tuple(sorted(v[j]for j in m[v.index(x^c)]))for x in range(8))
               for v in PERMS for c in range(8))

def settle(m,x,r,a,b,i,j,k,f,g):
    """i then j then k are made final.  A parked pair forces the moving
    bit to flip exactly when the requested vertex is missing."""
    u=r
    if f and ((i&r)|((j+k)&b))in m[(i&x)|((j+k)&a)]:u^=i
    if g and (((i+j)&u)|(k&b))in m[((i+j)&x)|(k&a)]:u^=j
    if u in m[x]:u^=k
    demand(u not in m[x],'adjacent holes')
    return u

def plan(m,x,r,a,b):
    choices={}
    for i,j,k in ORDERS:
        for f,g in product(range(2),repeat=2):
            step=(i,j,k,f,g)
            outcome=settle(m,x,r,a,b,*step)
            choices.setdefault(outcome,step)
    return choices

def pick(m):
    w=8-len(m[0])
    demand(w in (4,5,6),'only middle widths')
    # A small preferred list. The fallback tries every ordered choice.
    preferred=[(0,0,0,3),(0,1,1,7),(0,7,3,3)]
    for t in preferred+list(product(range(8),repeat=4)):
        result=plan(m,*t)
        if len(result)==w:
            demand(set(result)==set(range(8))-set(m[t[0]]),'wrong corners')
            return t,result
    raise AssertionError(m)

def word(t,b,index=0):
    """Use a private point immediately before the requested terminal."""
    tr=((21,28),(19,29))[t][b]
    parent=PARENT[tr]
    for chart in range(16):
        h,r,x,y,w=route(ROUTE[parent],chart)
        if x[1]==LINKS[index][t]:break
    else:raise ValueError('no parent')
    u,v=[physical(q,chart)for q in SKELETON[parent]]
    path=[a for a in range(8)if u[1]>>a&1==0]+w
    demand((h,r)==(t,b)and len(w)==1 and len(path)==4 and
           execute((0,255),path[:-1])==u and execute(u,w)==x and execute(v,w)==y,
           'cannot force the last return')
    return tuple(path)

def schedules(t,s,indices=(0,0,0)):
    """Universal template. Each axis publishes twice. The second publication
    may occur before or after an earlier module has reached its final fork."""
    x,r,a,b=t
    i,j,k,f,g=s
    seq=PUBLISH.copy()
    def invoke(h,w):
        seq.extend((AX.index(h),z)for z in w)
    def front(h):
        return word(int(a&h!=0),int(b&h!=0),indices[AX.index(h)])
    def back(h):
        return tuple(z for z in range(8)if z not in front(h))+(8,9,10,11)
    def finish(h):
        invoke(h,word(int(x&h!=0),int(r&h!=0),indices[AX.index(h)]))
    invoke(i,front(i)+back(i))
    if f:
        invoke(j,front(j));invoke(k,front(k))
    else:
        invoke(j,front(j)+back(j))
        if not g:invoke(k,front(k)+back(k))
    finish(i)
    if f:invoke(j,back(j))
    if g and not f:invoke(k,front(k))
    if f and not g:invoke(k,back(k))
    finish(j)
    if g:invoke(k,back(k))
    finish(k)
    return seq

def local(seq):
    return tuple(tuple(a for j,a in seq if j==i)for i in range(3))

def audit():
    routes=[]
    for j,t,b in product(range(4),range(2),range(2)):
        v=word(t,b,j)
        routes.append((j,t,b,v,execute((0,255),v)))
    result=[]
    for w in (4,5,6,7):
        search,n,tables=ties(w)
        counts=Counter(canon(m)for m in tables)
        demand(len(counts)=={4:1,5:6,6:6,7:1}[w],'orbit count')
        cert=[]
        for m,count in sorted(counts.items()):
            if w==7:
                demand(m==((7,),)*8,'penultimate')
                continue
            t,choices=pick(m)
            logs={local(schedules(t,s))for s in choices.values()}
            demand(len(logs)==1,'local words disagree')
            cert.append(dict(missing=m,size=count,target=t,steps=sorted(choices.items())))
        result.append(dict(width=w,leaves=n,counts=len(tables),orbits=len(counts),search=search,schedules=cert))
    return dict(routes=routes,middle=result)

def test_machine(m,w,ix):
    M=tuple(map(tuple,PROFILES[w]))
    t,choices=pick(M)
    x,r,a,b=t
    logs=None
    classes={}
    for i,j,k in ORDERS:
        for f,g in product((0,1),repeat=2):
            s=(i,j,k,f,g)
            seq=schedules(t,s,ix)
            h=local(seq)
            if logs is None:logs=h
            demand(logs==h and len(seq)==60 and all(len(v)==20 and v.count(11)==2 for v in h),'changed tape')
            state,c=run(m,seq)
            goal=tuple((0,LINKS[index][int(x&v!=0)])for index,v in zip(ix,AX))
            demand(state==goal,'different physical cuts')
            p=settle(M,*t,*s)
            demand(classes.setdefault(p,c)==c,'inconsistent selector',p,c)
    demand(len(set(classes.values()))==w==len(classes),'not all final codes')
    return dict(parameters=t,words=logs,point=goal,codes=sorted(classes.items()),steps=sorted(choices.items()))

def special(m):
    """Keep the unused axis on a separated early registration. The other
    two pass through the pair of private low parents, in the frozen slab."""
    pre=PUBLISH.copy();finish=[]
    for i,a in enumerate(m.masks):
        j=(a&-a).bit_length()-1
        demand(j>=0,'no reported registration available')
        r=6-2*j
        # Two unreturned identities on the one class not blocking j.
        pre.extend((i,v)for v in range(8)if v not in (r,r+1))
        pre.append((i,8+j))
        full=[r,r+1]+[8+v for v in range(3)if v!=j]+[11]
        finish.append([(i,v)for v in full+list(word(0,0))])
    def seq(last):
        u=pre.copy()
        for i in range(3):
            if i!=last:u.extend(finish[i][:-1])
        for i in range(3):
            if i!=last:u.append(finish[i][-1])
        return u+finish[last]
    records=[run(m,seq(i))for i in range(3)]
    demand(len({local(seq(i))for i in range(3)})==1 and len({r[1]for r in records})==3 and
           {r[0]for r in records}=={((0,197),)*3},'failed three-way split',records)
    return dict(words=local(seq(0)),point=records[0][0],codes=[r[1]for r in records],
                sequences=[seq(i)for i in range(3)])

def check(tmp,exe):
    out=audit()
    examples=[]
    for w,mask in ([(w,(0,0,0))for w in (4,5,6)]+[(3,(1,1,1)),(3,(1,3,3)),(3,(7,7,7))]):
        p=choose(w,mask)
        dst=tmp/'fixed.bin'
        replay(exe,plan=p,output=dst)
        m=Machine(dst)
        if w>3:
            tests=[test_machine(m,w,ix)for ix in product(range(4),repeat=3)]
            item=dict(plan=p,example=tests[0],named_triples=len(tests),schedules=24*len(tests))
        else:item=dict(plan=p,example=special(m),schedules=3)
        examples.append(item)
    return dict(**out,examples=examples)

if __name__=='__main__':
    with tempfile.TemporaryDirectory()as d:
        z=Path(d)
        res=check(z,compile_cpp('replay.cpp',z))
        print(json.dumps(res,indent=1))
