"""A direction test using only generators. All indices are zero based.
A generator has arrays perm, sign, shift; target j reads perm[j].
There is no enumeration of group elements, schedules or controllers here.
"""
from collections import deque
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from basis import need

def after(g,h):
    return g[0]*h[0],(g[0]*h[1]+g[1])%3
def inv(g):
    return g[0],(-g[0]*g[1])%3
def move(g,x):
    return (g[0]*x+g[1])%3

def graph(n,gens):
    need(type(n)is int and n>=1 and type(gens)is list,'copies and generators')
    G=[[]for _ in range(n)]
    for a,g in enumerate(gens,1):
        need(type(g)is dict and set(g)=={'perm','sign','shift'},'generator keys')
        p,s,t=g['perm'],g['sign'],g['shift']
        need(all(type(v)is list and len(v)==n and all(type(k)is int for k in v)for v in (p,s,t)),
             'one integer per output coordinate')
        need(sorted(p)==list(range(n))and all(x in (1,-1)for x in s)
             and all(x in range(3)for x in t),'signed permutation with shifts in F3')
        for j,i in enumerate(p):
            w=s[j],t[j]
            G[i].append((j,w,a));G[j].append((i,inv(w),-a))
    return G

def verify_word(G,root,path):
    i=root;v=(1,0)
    for k in path:
        edges=[e for e in G[i]if e[2]==k]
        need(len(edges)==1,'unknown generator')
        i,w,j=edges[0]
        v=after(w,v)
    need(i==root and v[0]==1 and v[1]in (1,2),'not a rotating loop')
    return v[1]

def solve(n,gens):
    G=graph(n,gens)
    T={};P={};records=[];table=[None]*n;fixed=1
    for r in range(n):
        if r in T:continue
        T[r]=(1,0);todo=[r];loops={}
        def trace(i):
            word=[]
            while i!=r:
                i,x=P[i]
                word.append(x)
            return word[::-1]
        for i in todo:
            for j,g,a in G[i]:
                v=after(g,T[i])
                if j not in T:
                    T[j]=v;P[j]=i,a;todo.append(j)
                e=after(inv(T[j]),v)
                if e not in loops:
                    loops[e]=trace(i)+[a]+[-k for k in reversed(trace(j))]
        ok=[z for z in range(3)if all(move(e,z)==z for e in loops)]
        data=dict(root=r,copies=sorted(todo),root_choices=ok)
        if ok:
            for i in todo:table[i]=move(T[i],ok[0])
        else:
            A=[(1,0),*loops]
            word=min((loops.get(x,[])+loops.get(y,[])for x,y in product(A,repeat=2)
                      if after(y,x)in [(1,1),(1,2)]),key=len)
            need(0<len(word)<=4*len(todo)-2,'long word')
            data.update(witness=word,shift=verify_word(G,r,word))
        records.append(data);fixed*=len(ok)
    for i,edges in enumerate(G):
        for j,g,_ in edges:
            need((table[i]is None and table[j]is None)or
                 (table[i]is not None and move(g,table[i])==table[j]),'not transported')
    bad=table.count(None)
    return dict(components=records,direction=table,obstruction=bool(bad),bad=bad,
                fixed_directions=fixed)

def bounds(n,bad):
    need(0<=bad<=n,'bad count')
    ordinary=52**n
    lo=57 if bad else 52
    for i in range(2,n+1):
        lo=(101*lo+1)//2
        if i<=3:lo=max(lo,52**i)
    hi=52**(n-bad)*57**bad
    need(lo<=hi,'price contradiction')
    res='fits' if hi<=ordinary else 'exceeds' if lo>ordinary else 'open'
    return dict(interval=[lo,hi],bits=[(i-1).bit_length()for i in (lo,hi)],budget=ordinary,result=res)

def run(task):
    need(type(task)is dict and set(task)=={'copies','generators'},'request')
    n=task['copies']
    row=solve(n,task['generators'])
    return dict(copies=n,**row,price=bounds(n,row['bad']))

def example(twist):
    return dict(copies=4,generators=[dict(perm=[2,0,1,3],sign=[1]*4,shift=[0,0,0,twist])])
def difference():
    a,b=[run(example(k))for k in (0,1)]
    L,U=a['price']['interval'];l,u=b['price']['interval']
    w=next(i for i in range(1,1000)if (U*i-1).bit_length()<(l*i-1).bit_length())
    need(w==293 and 2**30<L*w<=U*w<=2**31<l*w<=u*w<=2**32,'bit crossing')
    return dict(plain=a,rotated=b,independent_counter=w,
                intervals=[[L*w,U*w],[l*w,u*w]],bits=[31,32])

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('file',nargs='?',type=Path,help='JSON with copies and generators')
    args=ap.parse_args()
    print(json.dumps(run(json.loads(args.file.read_text(encoding='utf-8-sig')))
                     if args.file else difference(),indent=2))
