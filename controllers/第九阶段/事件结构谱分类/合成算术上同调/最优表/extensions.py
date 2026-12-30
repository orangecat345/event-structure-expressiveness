"""All optimal cyclic extensions for fixed action labels, modulo state renaming.
Keep only edges used by some legal history. Kernels ordered d,a,b,c.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys,json
from starproof import patterns,need,HERE,counted,order
sys.path.insert(1,str(HERE.parent/'循环接口'))
import cyclic as C

def choices(table,i):
    Z=[k for k,t in enumerate(table) if t['blocked']==7 and t['next'][i]is None]
    W=[k for k,t in enumerate(table) if t['blocked']==7 and t['next'][i] in Z]
    # (T after one return, T before either return, B0 after T, B1 after T)
    ret=[]
    for u in Z:
        for b in W:
            h=table[b]['next'][i]
            ret.append((u,b,h,h))
        for b in Z:
            if b==u:continue
            ret.extend((u,b,p,q) for p,q in product(Z,repeat=2) if b not in (p,q))
    need(len(ret)==len(set(ret)),'duplicate')
    return dict(Z=Z,W=W,choices=ret)

def install(G,A,choice):
    """Codes 0..42 for the post-fire subsystem. The other codes
    42+x record exactly X=x, with Y empty and X nonempty.
    """
    names,tab,_=C.structure(C.FULL)
    R=[dict(out=[7^t['blocked'],0,0,0],next=[None]*12) for t in A['table']]
    R.extend(dict(out=[7^x,int(x==7),0,0],next=[None]*12)for x in range(1,8))
    def label(i,b):return 4+2*((i-1)%4)+b
    def put(s,b,k):
        need(R[s]['next'][b] in (None,k),'inconsistent extension')
        R[s]['next'][b]=k
    for s,t in enumerate(A['table']):
        for i,k in enumerate(t['next']):
            if k is not None:
                for b in (0,1):put(s,label(i,b),k)
    states={x:k for k,t in enumerate(G)for x in t if len(t)==1}
    empty=states[(0,)*4]
    for x in range(8):
        for i in range(3):
            if not x>>i&1:put(42+x if x else empty,i,42+(x|1<<i))
    put(49,3,A['start'])
    for i,(u,b,p,q) in enumerate(choice,1):
        a=3-i;done=42+(1<<a)
        for m,k in ((1,u),(2,b)):
            s=states[tuple(m if j==i else 0 for j in range(4))]
            put(s,a,k)
        put(u,label(i,0),done);put(u,label(i,1),done)
        put(b,label(i,0),p);put(b,label(i,1),q)
        put(p,label(i,1),done);put(q,label(i,0),done)
    return dict(actions=names,start=empty,table=R)

def audit():
    z=[];total=Counter()
    for G in patterns():
        A=counted(order.H,(2,)*4,G)
        data=[choices(A['table'],i)for i in range(1,4)]
        freq=Counter();limits=set();seen=set()
        for choice in product(*(t['choices']for t in data)):
            a=install(G,A,choice)
            sig=tuple(tuple(t['next'])for t in a['table'])
            need(sig not in seen,'identical legal graph')
            seen.add(sig)
            info=C.validate(C.FULL,0,0,False,a)
            h=8+sum((u!=p)+(u!=q)for u,b,p,q in choice)
            need(len(info['split'])==h and info['width']==2,'extra splits')
            freq[h]+=1;total[h]+=1
            limits.update(tuple(t[0:2])for t in info['split'] if t[0]==0)
        need(len(limits)==8,'forced locus')
        need(freq=={8:36,9:240,10:510},'extension count')
        z.append(dict(lengths=[(len(t['Z']),len(t['W']),len(t['choices']))for t in data],
                      forced=sorted(limits),extensions=len(seen),distribution=dict(freq)))
    return dict(patterns=z,total=sum(total.values()),distribution=dict(total))
if __name__=='__main__':print(json.dumps(audit(),indent=2))
