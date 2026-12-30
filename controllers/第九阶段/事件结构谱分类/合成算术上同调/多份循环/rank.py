"""Translation rank of a signed affine action, with and without copy permutations.

Rows act on the right during sifting. A transversal stores actual affine elements,
not just their linear images. Once all signed rows agree with the identity, the
remainder is an element of F_3^n. No list of group elements is built.
"""
from collections import deque
from math import prod
import sys,json
from pathlib import Path
from argparse import ArgumentParser
import price,independent
from price import need,monodromy

def mul(g,h):
    p,s,b=g
    r,t,c=h
    return (tuple(r[i]for i in p),tuple(a*t[i] for i,a in zip(p,s)),
            tuple((a*c[i]+v)%3 for i,a,v in zip(p,s,b)))

def inv(g):
    p,s,b=g
    u=[0]*len(p)
    for j,i in enumerate(p):u[i]=j
    return tuple(u),tuple(s[i]for i in u),tuple((-s[i]*b[i])%3 for i in u)

def inputs(n,gens):
    monodromy.graph(n,gens)
    unit=tuple(range(n)),(1,)*n,(0,)*n
    return unit,[(tuple(g['perm']),tuple(g['sign']),tuple(b%3 for b in g['shift']))for g in gens]

def chain(n,gens):
    unit,raw=inputs(n,gens)
    W=[unit]+raw;inverse=[inv(g)for g in W]
    levels=[{}for i in range(n)]
    echelon={};cert=[]
    strong={};todo=deque()
    def store(g,word,depth,flip=False):
        word=list(word)
        if flip:g=inv(g);word=[-i for i in reversed(word)]
        k=len(W)
        W.append(g);inverse.append(inv(g));cert.append([depth,word])
        if depth<n:strong[k]=depth
        else:strong[k]=n
        for j,h in strong.items():
            if h<n and h<=depth:todo.append((j,k))
            if j!=k and depth<n and depth<=h:todo.append((k,j))
        return k
    def sift(g,word):
        for i,R in enumerate(levels):
            tag=(g[0][i],g[1][i])
            if tag==(i,1):continue
            if tag not in R:
                R[tag]=store(g,word,i)
                return
            word.append(-R[tag]);g=mul(g,inverse[R[tag]])
        need(g[:2]==unit[:2],'linear remainder')
        b=g[2]
        for i in range(n):
            if b[i]==0:continue
            if i not in echelon:
                echelon[i]=store((*unit[:2],b),word,n+i,b[i]==2)
                return
            k=echelon[i]
            a=b[i]
            word.append(-k if a==1 else k)
            b=tuple((x-a*y)%3 for x,y in zip(b,W[k][2]))
        need(not any(b),'translation remainder')
    for i,g in enumerate(raw,1):sift(g,[i])
    tested=0
    while todo:
        j,k=todo.popleft()
        sift(mul(W[j],W[k]),[j,k]);tested+=1
    piv=sorted(echelon)
    rows=[W[echelon[i]][2] for i in piv]
    sizes=[1+len(t)for t in levels]
    out=dict(copies=n,rank=len(piv),pivots=piv,rows=[list(x)for x in rows],orbits=sizes,
             linear_order=prod(sizes),effective_order=prod(sizes)*3**len(piv),
             tests=tested,certificate=cert)
    return out

def verify(n,gens,c):
    """Reconstruct words, verify sifting and closure from the final tables only."""
    one,raw=inputs(n,gens)
    X=[one]+raw
    rep=[{(i,1):one}for i in range(n)]
    piv={}
    for d,word in c['certificate']:
        need(type(d)is int and 0<=d<2*n and word,'bad level or empty word')
        x=one
        for a in word:
            need(type(a)is int and 0<abs(a)<len(X),'unknown reference')
            x=mul(x,X[a]if a>0 else inv(X[-a]))
        X.append(x)
        u,v,b=x
        for i in range(min(n,d)):need((u[i],v[i])==(i,1),'earlier signed row moved')
        if d<n:
            need((u[d],v[d]) not in rep[d],'repeated signed row')
            rep[d][u[d],v[d]]=x
        else:
            j=d-n
            need(j not in piv and b[j]==1 and not any(b[:j]),'invalid pivot')
            piv[j]=x
    def test(x,depth):
        for j in range(depth,n):
            k=x[0][j],x[1][j]
            need(k in rep[j],'not closed')
            if k!=(j,1):x=mul(x,inv(rep[j][k]))
        need(x[:2]==one[:2],'residual movement')
        for j in sorted(piv):
            if x[2][j]:x=mul(x,inv(piv[j])if x[2][j]==1 else piv[j])
        need(x==one,'nonzero remainder')
    for g in raw:test(g,0)
    pool=list(piv.values())
    for i in reversed(range(n)):
        pool.extend(t for t in rep[i].values()if t!=one)
        for t in rep[i].values():
            if t==one:continue
            for h in pool:test(mul(t,h),i)
    sizes=[len(r)for r in rep]
    need(c['copies']==n and sizes==c['orbits']and c['linear_order']==prod(sizes)and
         c['rank']==len(piv)and c['pivots']==sorted(piv)and
         c['rows']==[list(piv[j][2])for j in sorted(piv)]and
         c['effective_order']==prod(sizes)*3**len(piv),'bad summary')
    return True

def rank_limit(n,r):
    need(type(n)is int and type(r)is int and n>0 and 0<=r<=n,'rank range')
    # On the slice of pivot axes the actions may be taken independently.
    # Apply the sharper restricted estimate to all pivots.
    low=independent.estimate(r)['low'] if r else 1
    for i in range(n-r):low=51*low
    return low

def solve(task,cert=False):
    base=price.solve(task)
    n=task['copies']
    G=task['generators']
    C=chain(n,G)
    verify(n,G,C)
    r=C['rank']
    need(r<=base['bad'],'rank greater than number of obstructed coordinates')
    if not cert:del C['certificate']
    low=rank_limit(n,r)
    p=base['price']
    p['low']=max(p['low'],low)
    p['bits'][0]=(p['low']-1).bit_length()
    p['exact']=p['low']==p['high']
    if p['low']>p['budget']:p['result']='exceeds'
    if n==r==5:p['product_forced']=True
    need(p['low']<=p['high'],'crossed constructive bound')
    return dict(**base,translations=C,rank_bound=low)

def paired(n):
    need(n>0 and n%2==0,'even copies')
    return dict(copies=n,generators=[dict(perm=list(range(n)),sign=[1]*n,
           shift=[int(i in (j,j+n//2))for i in range(n)])for j in range(n//2)])

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('file',nargs='?',type=Path)
    ap.add_argument('--certificate',action='store_true',help='include multiplication words')
    arg=ap.parse_args()
    task=json.loads(arg.file.read_text(encoding='utf-8-sig'))if arg.file else paired(24)
    print(json.dumps(solve(task,arg.certificate),indent=2))
