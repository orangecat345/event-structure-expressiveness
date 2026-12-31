"""Axis commutation prices and real adjacent-swap witnesses.

Histories use the numbered controller interface. A swap witness is checked
twice, once by direct replay and once by projection onto each module.
"""
from itertools import product,combinations
from pathlib import Path
from math import prod
from collections import Counter,deque
from functools import lru_cache
import json, tempfile
from reference import HERE,demand
from corner import step
from controller import choose,Machine,compare,replay,compile_cpp
from rigidity import groups
from observed import price

def independent(masks,w):
    """Exact with pairwise inter-module commutation for q-floor(log2 w)<=10.
    With larger pure part this remains a certified construction only."""
    demand(w>=1 and all(type(v)==int and 0<=v<8 for v in masks),'invalid contract')
    n=sorted((50+2*v.bit_count()for v in masks),reverse=True)
    pure=max(len(n)-w.bit_length()+1,0)
    return prod(u+2*(i<pure) for i,u in enumerate(n)),pure

def pairprice(a,b,w):
    return (a+2)*(b+2) if w==1 else a*b+{2:78,3:16}.get(w,0)
def cutprice(masks,w,k):
    demand(len(masks)==3 and k in range(3) and w>=1,'bad partition')
    n=[50+2*j.bit_count() for j in masks]
    x=n[k]
    a,b=(n[i]for i in range(3)if i!=k)
    if w==1:return (x+2)*(a+2)*(b+2)
    return min((x+2)*pairprice(a,b,w),x*pairprice(a,b,w//2))
def arithmetic():
    demand(52**17<2*50**17 and 52**18>2*50**18,'range')
    for a,b,c in product((50,52,54,56),repeat=3):
        for r in (16,78):
            target=(a+2)*(b*c+r)
            demand(a*(b+2)*(c+2)>target and
                   (a+3)*b*c+38*r>target and (a+4)*b*c>target,'partition bound')
        demand(78*a<2*b*c,'second option')
    counts=Counter()
    for masks in product(range(8),repeat=3):
        for w in range(1,9):
            raw=price(tuple(2*j.bit_count()for j in masks),w)
            cut=min(cutprice(masks,w,k)for k in range(3))
            separate=independent(masks,w)[0]
            demand(raw<=cut<=separate<2*prod(50+2*j.bit_count()for j in masks),'ordering')
            counts[w,raw==cut,cut==separate]+=1
    demand(counts[3,True,False]==331 and counts[3,False,False]==181,'mask split')
    table=[(w,price([0]*3,w),cutprice([0]*3,w,0),independent([0]*3,w)[0])for w in range(1,9)]
    demand([t[2:]for t in table]==[(140608,140608),(134056,135200),(130832,135200),
        (128900,130000),(128900,130000),(125800,130000),(125800,130000),(125000,125000)],'price list',table)
    return dict(ordinary=table,count=sorted([*k,n]for k,n in counts.items()))

def reach(half):
    H=groups(half)
    initial=[j for j,G in enumerate(H)if 255 in G]
    demand(len(initial)==1,'wrong reset cell')
    moves={}
    for j,G in enumerate(H):
        for a in range(8):
            W={x^(1<<a)for x in G if x>>a&1}
            if not W:continue
            goal=[k for k,K in enumerate(H)if W<=K]
            demand(len(goal)==1,'ambiguous common action',j,a,goal)
            moves[j,a]=goal[0]
    root=(initial[0],255)
    visit={root:()}
    todo=deque([root])
    while todo:
        j,x=todo.popleft()
        for a in range(8):
            if x>>a&1:
                nxt=moves[j,a],x^(1<<a)
                if nxt not in visit:
                    visit[nxt]=visit[j,x]+(a,)
                    todo.append(nxt)
    demand(set(visit)=={(j,x)for j,h in enumerate(H)for x in h},'lost named pair')
    forks={}
    for x in range(256):
        occ=[j for j,h in enumerate(H)if x in h]
        if len(occ)>1:forks[x]=[(j,visit[j,x])for j in occ]
    demand(len(forks)==(4 if half else 8) and all(len(t)==2 for t in forks.values()),'forks')
    return dict(transitions=len(moves),pairs=len(visit),forks=forks)

def run(m,word):
    S=[(0,0)]*3
    c=m.start
    for i,a in word:
        new=step(S[i],a)
        demand(new is not None,'bad actual input',i,a,S)
        S[i]=new
        c=m.step(c,i,a)
        compare(m,S,c)
    return tuple(S),c

def exchange(m,prefix,suffix1,suffix2):
    A=prefix+suffix1
    B=prefix+suffix2
    u,c=run(m,A);v,d=run(m,B)
    demand(u==v and c!=d and m.read(c)==m.read(d),'no witness')
    diff=[k for k,(x,y)in enumerate(zip(A,B))if x!=y]
    demand(len(diff)==2 and diff[0]+1==diff[1],'not adjacent')
    i=diff[0]
    demand(A[i]==B[i+1] and A[i+1]==B[i]and A[i][0]!=A[i+1][0] and max(A[i][1],B[i][1])<8,'not a return swap')
    for j in range(3):
        demand([a for k,a in A if j==k]==[a for k,a in B if j==k],'local word changed')
    cut,old=run(m,A[:i])
    first=run(m,A[:i+2]);second=run(m,B[:i+2])
    demand(first[0]==second[0] and first[1]!=second[1],'no immediate split')
    return dict(before=A[:i],old=old,cut=cut,swap=A[i:i+2],after=first[0],results=[first[1],second[1]],
                tail=A[i+2:],end=u,final=[c,d],answer=m.read(c))

PUBLISH=[(i,a)for i in range(3) for a in (8,9,10,11)]
def block_swap(m,prefix,left,right):
    A=left+right
    B=right+left
    if run(m,prefix+A)[1]==run(m,prefix+B)[1]:return None
    for j in range(len(left),len(A)):
        for i in range(j,j-len(left),-1):
            B=list(A)
            B[i],B[i-1]=B[i-1],B[i]
            if run(m,prefix+A)[1]!=run(m,prefix+B)[1]:
                return exchange(m,prefix,A,B)
            A=B
    raise AssertionError('missing adjacent split')

def witnesses(m,plan,standard,short):
    """One explicit exchange per claimed pair on the selected exported machine."""
    scheme=plan['scheme'];d=plan['special'];w=plan['width']
    domains=[short if scheme=='restricted'and i==d else standard for i in range(3)]
    result=[]
    for x,y in combinations(range(3),2):
        z=3-x-y
        if w in (2,3)and scheme=='pair'and z!=d:continue
        # Freeze z at a fork or a full pending point. For R,S we can
        # additionally freeze a named visible early registration.
        start=PUBLISH.copy()
        if scheme in ('standard','restricted'):
            mask=plan['masks'][z]
            j=(mask&-mask).bit_length()-1
            free=6-2*j
            start+=[(z,a)for a in range(8)if a//2!=free//2]+[(z,8+j)]
        zwords=([[]]if w<=3 else [[(z,a)for a in word]for col in domains[z].values()for _,word in col])
        done=False
        for seq in zwords:
            for (a,u),(b,v)in product(*[list(di.items())for di in (domains[x],domains[y])]):
                for (_,p),(_,q)in product(u,v):
                    row=block_swap(m,start+seq,[(x,j)for j in p],[(y,j)for j in q])
                    if row:
                        result.append(dict(axes=(x,y),**row))
                        done=True
                        break
                if done:break
            if done:break
        demand(done,'no witness',plan,x,y)
    return result

def verify(tmp,exe):
    std=reach(False);short=reach(True)
    trials=[]
    dst=tmp/'demo.bin'
    for w,mask in [(w,(0,0,0))for w in range(2,8)]+[(3,(1,3,3)),(3,(7,7,7))]:
        plan=choose(w,mask)
        replay(exe,plan=plan,output=dst)
        table=Machine(dst)
        hits=witnesses(table,plan,std['forks'],short['forks'])
        trials.append(dict(width=w,masks=mask,hits=hits))
        if mask==(0,0,0) and w==3:
            prior=PUBLISH[4:]+[(2,1),(2,6),(1,1),(1,6)]
            tail=[(1,3),(2,3)]
            example=exchange(table,prior,[(1,7),(2,7)]+tail,[(2,7),(1,7)]+tail)
            demand(example['old']==1750 and example['results']==[1698,1697]and example['final']==[1471,979],'book trace')
    return dict(prices=arithmetic(),full=std,five=short,lesson=example,trials=trials)

if __name__=='__main__':
    with tempfile.TemporaryDirectory()as root:
        tmp=Path(root)
        res=verify(tmp,compile_cpp('replay.cpp',tmp))
        print(json.dumps(res,indent=1))
