"""Exact state/record Pareto frontier for a labelled, configuration-output
prime event structure. Occurrence identifiers are not input labels.
"""
from itertools import product
from collections import Counter
from math import prod
from pathlib import Path
import json,argparse,sys
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent))
from basis import need

def valid(k,p):
    need(type(k)is int and type(p)is int and k>=2 and p>=2,'k,p must be integers >= 2')

def table(k,p):
    valid(k,p)
    # 0..k-1 = U, k = B, k+1+j = A_j.
    return range(k+p+1)
def obs(k,z):return int(z>=k)
def label(k,j):return k+1+j
def steps(k,p,z,a):
    """Ordinary N/G, terminating tests P and final R/S.
    This transition function is a readout map, not an enabledness test.
    """
    if a=='N' and z<k:return (z+1)%k
    if a=='G':
        if z<k:return k if z==0 else label(k,0)
        return int(z>k)
    if a=='P'and z>k:return z-1 if z>k+1 else 0
    if z>=k and a in 'NRS':
        if z==k:return k
        return label(k,0 if a=='S'else (z-k)%p)
    raise ValueError('illegal label')

def coarse(k,p,z,a):
    # 0 = U and 1+j = A_j; also the p alternatives for B.
    if z==0:
        if a=='N':return 0
        if a=='G':return 1
    if 1<=z<=p:
        if a=='G':return 0
        if a in 'NR':return z%p+1
        if a=='S':return 1
        if a=='P':return z-1
    raise ValueError('illegal compact update')

def trace(k,p,z,word,compact=False):
    f=coarse if compact else steps
    for a in word:z=f(k,p,z,a)
    return z

def arc(k,p,z,t):
    """A word from any ordinary summary z to a requested t."""
    s=''
    if z>=k:s='G';z=steps(k,p,z,'G')
    i=t if t<k else int(t!=k)
    s+='N'*((i-z)%k)
    if t>=k:s+='G'+'N'*max(t-k-1,0)
    return s

def sync(k,p,z,t):
    """Two indistinguished but different summary values. Return two words,
    one taking the pair to distinct U and a second taking it to B,A0."""
    need(z!=t and obs(k,z)==obs(k,t)and min(z,t)<=k,'incompatible inputs')
    s='G'if z>=k else ''
    x=trace(k,p,z,s)
    s+='N'*((-x)%k)
    return s,s+'G'

def shuffles(p):
    return ['R'*(p-1-j)+'S'+'R'*j for j in range(p)]

def basic(k,p):
    V=table(k,p)
    n=0;d=0;m=0
    for z,t in product(V,repeat=2):
        u=arc(k,p,z,t)
        need(trace(k,p,z,u)==t and len(u)<=k+p+2,'ordinary path')
        m=max(m,len(u))
        if z==t or obs(k,z)!=obs(k,t):continue
        if min(z,t)>k:
            w='P'*(min(z,t)-k)
            need(obs(k,trace(k,p,z,w))!=obs(k,trace(k,p,t,w)),'missed distinction')
            d+=1
        else:
            a,b=sync(k,p,z,t)
            need(trace(k,p,z,a)==0<trace(k,p,t,a)<k,'first orientation')
            for j in range(p):
                w=b+'N'*j
                need(trace(k,p,z,w)==k and trace(k,p,t,w)==label(k,j),'second orientation')
                m=max(m,len(w))
            n+=1
    need(n==k*(k-1)+2*p and d==p*(p-1)and m<=k+p+2,'pairs')
    S=shuffles(p)
    for j,w in enumerate(S):
        need(trace(k,p,k,w)==k and trace(k,p,label(k,0),w)==label(k,j),'reversal')
        need(all(trace(k,p,r,w,True)==1+j for r in range(1,p+1)),'memory')
    # The compact implementation is checked on the whole readout relation.
    def options(z):
        if z<k:return {0}
        if z==k:return set(range(1,p+1))
        return {z-k}
    used=0
    for z in V:
        for r in options(z):
            need(obs(k,z)==int(r>0),'bad report')
            for a in ('NG' if z<k else 'NGRS'if z==k else 'NGRSP'):
                need(coarse(k,p,r,a) in options(steps(k,p,z,a)),'simulation')
                used+=1
    return dict(k=k,p=p,ordinary=len(V),compatible=n,probes=d,longest=m,
                simulation_moves=used,orders=len(S),compact=p+1)

def reduce_rows(rows):
    best=None;out={}
    for w,c,H in sorted(rows):
        if best is None or c<best:
            best=c;out[w]=(c,H)
    return out

def frontier(params):
    """One state for each undominated (width,cost); ties keep one witness."""
    D={1:(1,())}
    for i,(k,p)in enumerate(params):
        valid(k,p)
        D=reduce_rows([(w,c*(k+p+1),H)for w,(c,H)in D.items()]+
                      [(w*p,c*(p+1),H+(i,))for w,(c,H)in D.items()])
    return [dict(width=w,codes=c,bits=(c-1).bit_length(),compact=list(H))for w,(c,H)in D.items()]

def evaluate(params,width=None,codes=None):
    need(len(params)>0,'no factors')
    D=frontier(params)
    out=dict(parameters=params,depth=[(len(params)+1)*(k+p+2) for k,p in params],
        E=D[0]['codes'],M=D[-1]['codes'],forced_at_M=D[-1]['width'],frontier=D)
    ok=[r for r in D if (width is None or r['width']<=width) and (codes is None or r['codes']<=codes)]
    if width is not None or codes is not None:
        out.update(feasible=bool(ok),cheapest=ok[-1]if ok else None,narrowest=ok[0]if ok else None)
    return out

def report():
    return [evaluate(t,codes=16)for t in ([(3,2),(7,2)],[(2,2),(9,2)])]

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--factor',nargs=2,type=int,action='append',metavar=('K','P'))
    cli.add_argument('--repeat',type=int,default=1)
    cli.add_argument('--width',type=int)
    cli.add_argument('--codes',type=int)
    a=cli.parse_args()
    if a.repeat<1 or a.repeat>1000:cli.error('expected 1..1000 repetitions')
    print(json.dumps(evaluate(a.factor*a.repeat,a.width,a.codes)if a.factor else report(),indent=2))
