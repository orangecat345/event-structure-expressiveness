"""Independent arithmetic, concrete input and bit-stream tests. No third-party packages."""
from itertools import product
from collections import defaultdict,Counter
from functools import lru_cache
from random import Random
import spectrum as C
import prefix as P
from spectrum import need

def direct(x,y,u,v,d):
    """Lane gates written as the disjunction of the three rectangles."""
    if d>max(79,239-u) or d>max(80,240-v):return False
    for l,r in zip(x,y):
        if l+33<u or r+34<v:return False
        if not((l>=52 and r>=131)or(l>=132 and r>=52)or(l>=131 and r>=82 and u==0)):return False
    return True

def samples(n,side,cap):
    add=33+side
    bands=([52,131,132]if not side else[52,82,131])+[max(cap+1,133)]
    yield (1,)*n
    for z in product(range(3),repeat=n):
        i=min(z)
        # Every possible clipped minimum for this word.
        for low in range(bands[i],max(bands[i]+1,min(cap-add+1,bands[i+1]))):
            yield tuple(low if v==i else bands[v]for v in z)

def mask(n):
    # TRUE for a row if and only if each coordinate reaches its threshold.
    x=list(samples(n,0,160))
    @lru_cache(None)
    def level(i,p):return sum(1<<j for j,r in enumerate(x)if r[i]>=p)
    def good(q):
        m=(1<<len(x))-1
        y,u,v,d=q
        need(v==d==0)
        for i,w in enumerate(y):
            # Direct use of the rectangles, independent of the decoder.
            r=level(i,52)if w>=131 else 0
            if u==0 and w>=82:r|=level(i,131)
            if w>=52:r|=level(i,132)
            m&=r&level(i,u-33)
        return m
    threshold=list(P.columns(n))
    need(len(threshold)==len(set(threshold))==P.number(n)==C.rank(n,160))
    need(len(x)==C.local(n,160,0))
    tables={};cols=set();decoded=0
    for t in threshold:
        q=P.invert(t)
        need(P.threshold(*q)==t)
        truth=good(q)
        need(truth!=0 and truth not in cols)
        cols.add(truth)
        s=P.send(n,t)
        if s not in tables:
            table=tables[s]=defaultdict(int)
            for j,item in enumerate(x):
                m=P.compress(item,s)
                need(len(s)+len(m)==P.cost(n))
                table[m]|=1<<j
        out=sum(b for m,b in tables[s].items() if P.respond(n,t,s,m))
        need(out==truth,n,t)
        decoded+=len(tables[s])
    # Distinct row profiles over the complete column family (partition refinement).
    def split(cols):
        blocks=[(1<<len(x))-1]
        for c in cols:
            new=[]
            for m in blocks:
                a=c&m
                if a:new.append(a)
                if a!=m:new.append(m^a)
            blocks=new
        return len(blocks)
    need(split(cols)==len(x))
    out=dict(n=n,rows=len(x),cols=len(cols),pairs=len(x)*len(cols),prefixes=len(tables),responses=decoded)
    if n==4:
        f=C.feedback(n,160,2)
        need(f['split']==[[0,98],[99,160]])
        info=[]
        for late in (False,True):
            table=defaultdict(int)
            for j,item in enumerate(x):table[C.encode(item,late)]|=1<<j
            need(set(table)==set(range([927,932][late])))
            local_cols=set()
            trits=(52,82,131)if not late else (52,131)
            for u in (range(99,161)if late else (0,1,85,*range(86,99))):
                for y in product(trits if not u else (52,131),repeat=n):
                    q=y,u,0,0
                    truth=good(q)
                    local_cols.add(truth)
                    outval=sum(b for m,b in table.items()if C.reply(*q,m))
                    need(outval==truth,late,u,y)
            need(split(local_cols)==len(table))
            info.append(dict(rows=len(table),cols=len(local_cols)))
        out['one_return_bit']=info
    return out

def residuals():
    result={}
    for r in [0,1,84,85,86,87,115,116,159,160,163,164,165,166,200]:
        for n in range(1,5):
            for i in range(2):
                a=[C.sender(x,r,i)for x in samples(n,i,r)]
                need(len(a)==len(set(a))==C.local(n,r,i))
            need(P.number(n,r)==C.rank(n,r))
        for n in range(1,4):
            raw=set()
            for u in range(r+1):
                for v in product([52,82,131],repeat=n):
                    raw.add(P.threshold(v,u,0,0))
            need(raw==set(P.columns(n,r)))
            need(all(P.threshold(*P.invert(a))==a for a in raw))
        result[r]=[C.local(4,r,i)for i in range(2)]+[P.number(4,r)]
    for s,t in [(0,0),(0,250),(199,0),(86,115),(165,165),(160,160),(171,170)]:
        single=set()
        for x in range(51,max(133,s-32)):
            for y in range(51,max(132,t-33)):
                a=C.shape((x,),(y,),s,t)
                if direct((x,),(y,),0,0,0):
                    h=0 if x<132 and y<131 else min(s,x+33)
                    need(a==(h,min(t,y+34)))
                else:need(a is None)
                single.add(a)
        need(len(single)==C.together(1,s,t))
        two={(min(x,u),min(y,v)) for x,y in single-{None} for u,v in single-{None}}|{None}
        need(len(two)==C.together(2,s,t)==C.together(4,s,t))
        # Saturation: the two-lane set is a rectangle and at most one extra row.
        formula=set(product(range(min(85,s),s+1),range(min(86,t),t+1)))
        formula.update((0,y)for y in range(min(86,t),min(164,t)+1))
        need(formula|{None}==two)
    return result

def packets():
    stats=[];c=[]
    for n in range(18):
        size=3**n
        h=0
        while 2**(h+1)-1<=size:h+=1
        rem=size+1-2**h
        z=1<<h
        for i in range(n):
            rem,d=divmod(rem,3)
            z+=d*c[i]
        need(rem==0 and (z-size)*2**n<=5**n)
        c.append(z)
        if not n:continue
        hist,pack=P.alphabet(n)
        need(P.budget(hist[n])==z)
        trit=[];other=[];seen=0;first=0
        for m in sorted(pack,reverse=True):
            for k in range(pack[m]):
                a=P.packet(n,m,k)
                need(first%(1<<m)==0)
                addr=bin((1<<P.cost(n))+first)[3:][:P.cost(n)-m]
                need(len(addr)+m==P.cost(n)and P.receive(n,addr)==a)
                if a.kind=='trit':
                    need(a.hi-a.lo+1==2**m-1)
                    for v in {a.lo,a.hi,(a.lo+a.hi)//2}:
                        need(P.trit_packet(n,v)==(m,k))
                    trit.append((a.lo,a.hi))
                else:
                    need(2**(m-1)<(a.hi-a.lo+1)*(2**n-1)+2<=2**m)
                    for t in (a.lo,a.hi):need(P.send(n,(t,)*n)==addr)
                    other.append((a.lo,a.hi))
                first+=1<<m;seen+=1
        for start,end,ls in [(0,size,trit),(53,128,other)]:
            for lo,hi in sorted(ls):
                need(start==lo<=hi)
                start=hi+1
            need(start==end)
        need(first==P.budget(pack)<=1<<P.cost(n))
        stats.append(dict(n=n,columns=P.number(n),bits=P.cost(n),trit=z,binary=first-z,
                          capacity=first,packets=seen))
    return stats

def gap():
    # Deliberately no logarithms or floating point. The analytic estimate
    # in the accompanying text covers n >= 65536.
    a=b=1
    bad=[]
    for n in range(1,65536):
        a*=3;b*=5
        if (((1<<a.bit_length())-a)<<n)<=b+(256<<(2*n)):bad.append(n)
    need(bad==list(range(1,16))+[17],bad)
    return dict(first=18,last=65535,exceptions_below=bad)

def trials():
    ran=Random(20261230)
    reg=Counter()
    for n in (1,2,3,4,5,7,9,12,14,16,17,18,20,24,32,48,64):
        for step in range(640):
            u=ran.choice((0,1,85,86,98,99,159,160,ran.randrange(161)))
            v=ran.choice((0,85,86,159,160,ran.randrange(161)))
            d=ran.choice((0,79,80,C.latest(u,v),C.latest(u,v)+1))
            y=tuple(ran.choice([52,81,82,130,131,132,180])for _ in range(n))
            if step%11==0:y=(51,)+y[1:]
            t=P.threshold(y,u,v,d)
            x=tuple(t)if t is not None else (200,)*n
            if step%4 in (1,2):
                i=ran.randrange(n)
                x=x[:i]+(x[i]+(1 if step%4==1 else -1),)+x[i+1:]
            elif step%4==3:
                x=tuple(ran.choice([1,51,52,53,126,127,128,130,131,132,195])for _ in y)
            truth=direct(x,y,u,v,d)
            need(C.closed_code(C.shape(x,y,160,160),u,v,d)==truth)
            need(P.talk(x,y,u,v,d)['answer']==truth)
            if n==4:need(C.talk(x,y,u,v,d)['result']==truth)
            reg['blocked'if t is None else 'yes'if truth else'no']+=1
    need(min(reg.values())>1000)
    return dict(reg)
