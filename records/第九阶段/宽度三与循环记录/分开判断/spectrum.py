"""Exact information cost for a common request on n ordered lanes.
Only for the joint two-platform raw contract proved in Entry.lean.
Integers in ps. The questioner holds Y,U,V,D. Each lane may have a
different pair of width guarantees. No probability or prior on inputs.
"""
from itertools import product
from collections import Counter
import argparse,json

def need(test,*msg):
    if not test:raise ValueError(*msg or ('invalid instance',))
def bits(k):
    need(k>0)
    return (k-1).bit_length()
def levels(lo,hi,b,c):
    """Number of min(b,w+c) for integer lo<=w<=hi; None denotes infinity."""
    return 1+(b if hi is None else min(b,hi+c))-min(b,lo+c)

def local(n,r,i):
    need(n>=1 and r>=0)
    # Three consecutive live classes. A record contains a word of n class
    # numbers, plus the capped minimum skew margin that is common to the word.
    l,m,c=(131,132,33)if i==0 else(82,131,34)
    a=levels(52,l-1,r,c)
    b=levels(l,m-1,r,c)
    h=levels(m,None,r,c)
    return 1+(3**n-2**n)*a+(2**n-1)*b+h

def together(n,s,t):
    need(n>=1 and s>=0 and t>=0)
    a=levels(52,None,s,33);p=levels(132,None,s,33)
    b=levels(52,None,t,34);q=levels(131,None,t,34)
    if n==1:return 1+a*q+p*(b-q)+(s>0)*levels(82,130,t,34)
    return 1+a*b+(s>0)*levels(52,130,t,34)

def rank(n,s):
    """Real rank of the common yes/no matrix (rows X), any nonnegative T."""
    a=levels(52,130,s,33);h=levels(132,None,s,33)
    return 3**n+(2**n-1)*(a-1)+(h-1)

def positive(n,s):
    """Number of live left messages and also rank, U restricted to 1..s."""
    need(s>0)
    return (2**n-1)*levels(52,131,s,33)+levels(132,None,s,33)

def feedback(n,s,q):
    """Best worst-case alphabet if the first q-way signal depends only on
    public request metadata, not Y. Optimal witnesses divide the U interval.
    The statement on alphabet size below is restricted to S<=163.
    """
    need(n>=1 and 0<=s<=163 and q>=1)
    count=max(0,s-85)
    def plan(k):
        early=1+3**n+(3**n-2**n)*k
        late=0 if count==k else 2+(2**n-1)*((count-k+q-2)//(q-1))
        return max(early,late),k,early,late
    a=min(plan(k)for k in range(count+1)if q>1 or k==count)
    z,k,first,other=a
    sets=[[0,min(85,s)+k]]
    if count>k:
        length=(count-k+q-2)//(q-1)
        sets.extend([r,min(r+length-1,s)]for r in range(86+k,s+1,length))
    need(sets[-1][1]==s and len(sets)<=q)
    return dict(alphabet=z,q=q,split=sets,zero_block=first,other_max=other,
                fixed_cost=bits(q)+bits(z),used_cost=bits(len(sets))+bits(z))

def count(n,s,t):
    a=local(n,s,0);b=local(n,t,1);w=together(n,s,t);r=rank(n,s)
    y=dict(n=n,S=s,T=t,left=a,right=b,joint=w,central_bits=bits(w),sender_bits=bits(a),
           yes_rank=r,protocol_lb=bits(r+1))
    if s>0:y['positive_left']=1+positive(n,s)
    # One-way X->Bob. A positive-only subprotocol may always be preceded
    # by one metadata bit separating the two regimes.
    options=[bits(a)]
    if s:options.append(1+bits(1+max(3**n,positive(n,s))))
    if s<=163:
        y['feedback']=[feedback(n,s,q) for q in (1,2,4,8,16,32,64)]
        options.extend(p['fixed_cost'] for p in y['feedback'])
    y['simple_ub']=min(options)
    # prefix.py attains the lower bound for S=160 at every positive n.
    y['protocol_ub']=y['protocol_lb'] if s==160 else y['simple_ub']
    need(y['protocol_lb']<=y['protocol_ub'])
    return y

def left(x):return int(x>=131)+int(x>=132)
def right(y):return int(y>=82)+int(y>=131)
def latest(u,v):return min(max(79,239-u),max(80,240-v))
def request(x,y,u,v,d):
    need(len(x)==len(y)>0 and min(*x,*y)>=1 and min(u,v,d)>=0)
    if d>latest(u,v):return False
    return all(i>=52 and j>=52 and (j>=131 or i>=132 or (i>=131 and u==0 and j>=82))
               and u<=i+33 and v<=j+34 for i,j in zip(x,y))

def sender(x,s,i=0):
    if min(x)<52:return None
    return (tuple(map((left,right)[i],x)),min(s,min(x)+(33,34)[i]))

def shape(x,y,s,t):
    """Return None if all requests fail, else the two coordinate cutoffs."""
    a=sender(x,s);b=sender(y,t,1)
    if a is None or b is None:return None
    h=a[1];k=b[1]
    for i,j in zip(a[0],b[0]):
        if i+j<2:return None
        if i==j==1:h=0
    return h,k

def closed_code(shape0,u,v,d):
    return bool(shape0 and u<=shape0[0] and v<=shape0[1] and d<=latest(u,v))

def cut(n,s,t,x,y,u,v,d):
    need(n==len(x)==len(y)and u<=s and v<=t)
    r=request(x,y,u,v,d)
    z=shape(x,y,s,t)
    need(r==closed_code(z,u,v,d))
    return dict(left=sender(x,s),right=sender(y,t,1),shape=z,pass_all=r)

def digits(w,base):
    return sum(a*base**i for i,a in enumerate(w))
def unpack(x,n,base):
    return tuple((x//(base**i))%base for i in range(n))

def weak(w):
    """Four ternary digits including zero. Rank by first position of zero."""
    a,b,c,d=w
    if not a:return b+3*c+9*d
    if not b:return 27+a-1+2*c+6*d
    if not c:return 45+a-1+2*(b-1)+4*d
    need(not d)
    return 57+a-1+2*(b-1)+4*(c-1)
INVERSE={weak(z):z for z in product(range(3),repeat=4) if 0 in z}
need(set(INVERSE)==set(range(65)))

def encode(x,late):
    need(len(x)==4 and min(x)>0)
    c=min(x)+33
    if late:
        if c<99:return 0
        a=digits([int(w>=132)for w in x],2)
        return 1+a if c>=160 else 17+15*(c-99)+a
    if c<85:return 0
    w=tuple(map(left,x))
    return 1+digits(w,3)if c>=98 else 82+65*(c-85)+weak(w)

def decode(m,late):
    need(0<=m<=(931 if late else 926))
    if m==0:return None
    if late:
        if m<17:return unpack(m-1,4,2),160
        return unpack((m-17)%15,4,2),99+(m-17)//15
    if m<82:return unpack(m-1,4,3),98
    return INVERSE[(m-82)%65],85+(m-82)//65

def reply(y,u,v,d,m):
    need(len(y)==4 and min(y)>0 and 0<=u<=160 and 0<=v<=160 and d>=0)
    a=decode(m,u>98)
    if not a or d>latest(u,v)or min(y)<52 or v>min(y)+34 or u>a[1]:return False
    if u>98:return all(i or j>=131 for i,j in zip(a[0],y))
    return all(i==2 or j>=131 or (not u and i==1 and j>=82) for i,j in zip(a[0],y))

def talk(x,y,u,v,d):
    b=u>98
    m=encode(x,b)
    result=reply(y,u,v,d,m)
    need(result==request(x,y,u,v,d))
    return dict(feedback=int(b),message=m,wire_order=f'{int(b)} '+format(m,'010b')[::-1],
                decoded=decode(m,b),result=result)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--table',nargs=3,type=int,metavar=('N','S','T'))
    p.add_argument('--x',nargs=4,type=int)
    p.add_argument('--y',nargs=4,type=int)
    p.add_argument('--ask',nargs=3,type=int,metavar=('U','V','D'))
    a=p.parse_args()
    if a.table:print(json.dumps(count(*a.table),indent=2))
    elif a.x and a.y and a.ask:
        print(json.dumps(dict(cut=cut(4,160,160,a.x,a.y,*a.ask),
             protocol=talk(a.x,a.y,*a.ask)),indent=2))
    else:
        print('S=T=160, n, one-way X, one-way Y, after pairing, rank, bits, interactive lower, simple upper, upper')
        for n in range(1,11):
            r=count(n,160,160)
            print(n,*[r[k]for k in ('left','right','joint','yes_rank','sender_bits','protocol_lb','simple_ub','protocol_ub')])
        print('4: feedback, maximal answer alphabet, total fixed bits')
        for q in (1,2,4,8,16,32,64):
            a=feedback(4,160,q);print(q,a['alphabet'],a['fixed_cost'])
