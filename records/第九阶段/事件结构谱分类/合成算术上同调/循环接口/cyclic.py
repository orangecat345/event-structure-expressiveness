"""Exact finite protocol resource prices for the triangle, up to two names per type.
No legal-trace enumeration. Inputs: three T, F and one B per named return.
Outputs: the enabled T mask, F permission, selected pending and registered bits.
"""
from pathlib import Path
import sys,argparse,json
from collections import defaultdict,Counter,deque
from functools import lru_cache
from itertools import product,combinations
from math import prod,comb
HERE=Path(__file__).resolve().parent
for loc in (HERE.parent,HERE.parent/'重数分界'):
    if str(loc) not in sys.path:sys.path.insert(0,str(loc))
from basis import need,bits,powers
import order,returns,threshold
H=returns.TRI
FREE=(4,2,1,0)
FULL=(2,2,2,2)
def shape(R):
    need(len(R)==4 and all(type(i)is int and 0<=i<=2 for i in R),'four capacities in 0..2')
def split(R,S):
    shape(R)
    need(0<=S<1<<sum(R),'bad return observation')
    labels=tuple(i for i,r in enumerate(R)for _ in range(r))
    v=tuple(sum((S>>j)&1 for j,t in enumerate(labels) if t==i)for i in range(4))
    return labels,v,tuple(r-k for r,k in zip(R,v))
def sparse(r):
    return r[3]==0 and sum(a>0 for a in r[:3])<=2

def base_price(r,erased):
    if r==FULL:return 45 if erased else 43
    if not r[3]:return prod(k+1 for k in r)
    # Noncovers with zero types included. This includes the one-support cases.
    return prod(k+1 for k in r[:3])+r[3]*(1+sum(r[:3]))

def formula(R=FULL,S=0,J=0,erased=False):
    labels,v,r=split(R,S)
    need(0<=J<8,'bad register observation')
    m=base_price(r,erased)
    k=sum(v)
    fees=[m<<k,7+sum((1<<x)-1 for x in v[:3]),
          sum((r[i]<<v[i])for i in range(3) if J&FREE[i]),0]
    if sparse(r):
        f=[i for i in range(3) if not J&FREE[i]]
        fees[3]=max([0]+[r[i]for i in f])+sum(((1<<v[i])-1)*r[i]for i in f)
    return dict(price=sum(fees),bits=(sum(fees)-1).bit_length(),hidden=r,visible=v,base=m,
        fees=dict(zip(('monitors','registered_only','named_registration','other'),fees)))

def report(R=FULL,S=0,J=0):
    a,b=[formula(R,S,J,e)for e in (False,True)]
    return dict(counts=R,reported_B=S,reported_T=J,history=a,erased=b,
                width_two=[a['price'],b['price']-1]if a!=b else [],
                packing_sharp=a==b)

def xs(n):
    return range(1<<n)

def cut_table(R):
    """Physical cuts, no automaton choices. R may contain zeros."""
    labels=split(R,0)[0];n=len(labels)
    names=['T1','T2','T3','F']+[chr(97+i)+str(j)for i,h in enumerate(R)for j in range(h)]
    U=returns.unions([H[i]for i in labels])
    tab={}
    for y,b in enumerate(U):
        for x in powers(b^7):
            enabled=7^b^x
            t={i.bit_length()-1:(x|i,y)for i in bits(enabled)}
            if x==7 and not y:t[3]=(0,(1<<n)-1)
            for a in bits(y):t[a.bit_length()+3]=(x,y^a)
            tab[x,y]=(enabled,bool(3 in t),t)
    return names,tab

def mask_counts(labels):
    C=[(0,0,0,0)]
    for i in labels:
        C.extend([x[:i]+(x[i]+1,)+x[i+1:]for x in C])
    return C

@lru_cache(None)
def palettes(r,erased):
    """The only overlapping covering in this family is the 43-state table."""
    shape(r)
    V=returns.box(r)
    if r==FULL:
        F=[[(b,c,d,a)for a,b,c,d in t] for t in order.blocks(45 if erased else 43)]
    elif min(r)>0:
        F=[row['members']for row in threshold.machine(r)['table']]
    elif r[3] and sum(a>0 for a in r[:3])==2:
        i,j=[h for h in range(3) if r[h]]
        F=returns.groups(lambda x:(x[i]+x[3],x[j]+x[3]),V)
    else:F=[[x]for x in V]
    need(len(F)==base_price(r,erased),'base count')
    W=defaultdict(list)
    for k,t in enumerate(F):
        for x in t:W[x].append(k)
    need(set(W)==set(V),'vector coverage')
    return {x:tuple(v)for x,v in W.items()}

@lru_cache(None)
def structure(R):
    a,b=cut_table(R)
    return a,b,mask_counts(split(R,0)[0])

def compile_cover(R=FULL,S=0,J=0,erased=False):
    """Independent code selector. The table must pass the named graph as well."""
    R=tuple(R)
    names,cuts,counts=structure(R)
    _,v,r=split(R,S)
    Z=palettes(r,erased)
    poor=sparse(r)
    def palette(x,y):
        h=counts[y&~S]
        if x==0:return Z[h]
        if not any(h):return (-x,)
        need(x in (1,2,4),'non-singleton with hidden returns')
        i=FREE.index(x)
        need(h[i]==sum(h),'unknown residual type')
        if x&J:return (-10-2*i-h[i],)
        if poor:return (-20-h[i],)
        # At this tower all other hidden types are full. The last i-steps
        # end one unit earlier, freeing the spare input for the new phase.
        return Z[r[:i]+(h[i]-1,)+r[i+1:]]
    mapping={c:tuple((c[1]&S,t)for t in palette(*c)) for c in cuts}
    obs={};edges=defaultdict(dict)
    for (x,y),(T,f,t) in cuts.items():
        out=(T,int(f),y&S,x&J)
        for s in mapping[x,y]:
            need(obs.setdefault(s,out)==out,'output clash')
            for b,c in t.items():
                e=edges[s]
                if b not in e:e[b]=set(mapping[c])
                else:e[b].intersection_update(mapping[c])
                need(e[b],'no common target')
    keys=sorted(obs)
    idx={s:i for i,s in enumerate(keys)}
    a=[dict(code=s,out=obs[s],next=[idx[min(edges[s][b])]if b in edges[s]else None
       for b in range(len(names))])for s in keys]
    return dict(actions=names,start=idx[min(mapping[0,0])],table=a)

def validate(R,S,J,erased,f,ref=None,detail=False):
    """BFS fixed point, including transitions across F, from power-on reset."""
    names,cuts,_=structure(tuple(R))
    if ref is not None:cuts=ref
    need(names==list(f['actions']),'alphabet')
    A=f['table']
    root=(0,0);start=f['start']
    todo=[(root,start)]
    reach=defaultdict(set)
    reach[root].add(start)
    seen=set()
    count=0
    for c,k in todo:
        x,y=c
        need(0<=k<len(A),'unassigned')
        T,fire,nexts=cuts[c]
        seen.add(k)
        need(tuple(A[k]['out'])==(T,int(fire),y&S,x&J),'wrong visible row')
        for a,l in nexts.items():
            t=A[k]['next'][a]
            need(type(t)is int,'missing action')
            count+=1
            if t not in reach[l]:reach[l].add(t);todo.append((l,t))
    need(set(reach)==set(cuts) and len(seen)==len(A),'missing pair')
    need(len(A)==formula(R,S,J,erased)['price'],'missed lower bound')
    W=max(map(len,reach.values()))
    need(W==(2 if tuple(R)==FULL and not S and not erased else 1),'width')
    splits=sorted([x,y,sorted(t)]for (x,y),t in reach.items() if len(t)>1)
    result=dict(cuts=len(cuts),edges=sum(len(t)for _,_,t in cuts.values()),
         pairs=len(todo),moves=count,states=len(A),width=W,split=splits)
    if detail:result['machine']=f
    return result

def compare(R=FULL,S=0,J=0,detail=False):
    W=report(R,S,J)
    for key,e in [('history',False),('erased',True)]:
        f=compile_cover(R,S,J,e)
        W[key]['test']=validate(R,S,J,e,f,detail=detail)
    return W

def demo_square(f):
    def follow(h):
        s=f['start'];a=f['actions']
        for x in h:s=f['table'][s]['next'][a.index(x)]
        return s,f['table'][s]['out']
    h=['T1','T2','T3','F','a0','d0']
    u=['a1','c0'];v=u[::-1]
    x,y=follow(h+u),follow(h+v)
    need(x[1]==y[1],'visible mismatch')
    return dict(prefix=h,order=u,other=v,states=[x[0],y[0]],out=x[1])

def powers_report(q,J=0):
    need(1<=q<=200 and 0<=J<8,'copies')
    n=7+2*J.bit_count()
    M=[1,43];E=[1,45]
    for i in range(2,q+1):
        M.append(max(41*M[-1],(97*M[-1]+30*41**(i-1)+2)//3))
        E.append((87*E[-1]+1)//2)
    out=[]
    for i in range(1,q+1):
        def slice_sum(v):return sum(comb(i,k)*n**(i-k)*v[k] for k in range(i+1))
        def line(v):
            a,b=slice_sum(v),(v[1]+n)**i
            need(a<=b,'bound')
            return dict(states=[a,b],bits=[(a-1).bit_length(),(b-1).bit_length()])
        a,b=line(M),line(E)
        out.append(dict(copies=i,history=a,erased=b,guaranteed_bit_gain=b['bits'][0]-a['bits'][1]))
    return out

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    f=lambda x:int(x,0)
    cli.add_argument('--counts',type=int,nargs=4,default=FULL)
    cli.add_argument('--reported-B',dest='S',type=f,default=0,help='selected named return bits, a0,a1,b0,b1,c0,c1,d0,d1 starting at bit 0')
    cli.add_argument('--reported-T',dest='J',type=f,default=0,help='selected registration bits, starting at bit 0')
    cli.add_argument('--detail',action='store_true')
    cli.add_argument('--copies',type=int,help='only supported for the 8-return contract, S=0')
    a=cli.parse_args()
    if a.copies is not None:
        if a.S or tuple(a.counts)!=FULL:cli.error('powers require all capacities 2 and no B outputs')
        r=powers_report(a.copies,a.J)
    else:r=compare(a.counts,a.S,a.J,a.detail)
    print(json.dumps(r,ensure_ascii=False,indent=2))
if __name__=='__main__':main()
