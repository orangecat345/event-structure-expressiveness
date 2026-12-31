"""Closed forms for a binary matrix with XOR kernel dimension exactly two.
Measure that dimension *after* moving single-writer ORs to the XOR list.
"""
from binary import *
from exact import as_cells,reduce
from join import simulate
def sizes(n,k):
    need(n>=k)
    return tuple(n//k+int(i<n%k)for i in range(k))
def C3(sizes,light=False):
    a,b,c=sizes
    return 2**(a+b+c-2)+2**a+2**b+2**c-(2 if light else 5)
def C2(sizes,light=False):
    a,b=sizes
    if min(a,b)<2:
        if light:return None
        return 2**(a+b-2)+2**a+2**b-3
    return (2**(a-1)+1)*(2**(b-1)+1)
def price(n,light=False):
    need(n>=3)
    x=C3(sizes(n,3),light)
    if n>=4 and light:x=min(x,C2(sizes(n,2),True))
    return x
def build(parts,pure=()):
    groups=[];n=sum(parts)
    k=0;rows=[]
    for b in parts:
        need(b>=1)
        p=[1<<(k+j)for j in range(b)]
        groups.append(sum(p));rows+=chain(p);k+=b
    full=(1<<n)-1
    if len(groups)==3:rows.append(('x',sum(x&-x for x in groups)))
    else:need(len(groups)==2)
    if len(groups)==3:
        for t,g in enumerate(groups):
            span=g^full
            if t in pure:rows.append(('o',span))
            elif g.bit_count()>=2:
                rows.extend(('o',span|(1<<i))for i in selected(g))
        if not any(op=='o'for op,x in rows):rows.append(('o',full))
    elif min(parts)<2:
        for t,g in enumerate(groups):
            for i in selected(full^g):
                if ('o',g|(1<<i))not in rows:rows.append(('o',g|(1<<i)))
    else:rows.extend(('o',g)for g in groups)
    return rows
def invariant(n,rows):
    h=()
    for op,v in rows:
        if op=='x':h=reduce(h,v)
        else:need(v.bit_count()>=2)
    need(len(h)==n-2)
def test(n):
    sizes3=sizes(n,3)
    table={}
    for k in (2,3):
        parts=sizes(n,k)
        for light in ([False]if k==2 and n==3 else[False,True]):
            g=build(parts,range(k)if light else ())
            invariant(n,g)
            r=simulate(n,list(as_cells(g)),light)
            target=(C2 if k==2 else C3)(parts,light)
            need(r['states']==target and price(n,light)<=target)
            if k==3 and not light:
                need(len(g)==n-2+max(1,sum(a for a in parts if a>=2)))
                need(r['max_writers']==max([3]+[n-a+1 for a in parts if a>=2]))
            table[str(k)+'-'+str(light)]=[parts,g,r]
    return table
def sweep(top):
    # Independent minimization over the two/three active type sizes.
    for n in range(3,top+1):
        p=sizes(n,3)
        k=price(n)
        need(k==C3(p)and C2(sizes(n,2))>k and price(n,True)>=k)
        for a in range(1,n//2+1):
            need(C2((a,n-a))>k)
            if a>=2:need(C2((a,n-a),True)>=price(n,True))
            for b in range(a,(n-a)//2+1):
                s=(a,b,n-a-b)
                need(C3(s)>=k and (C3(s)==k)==(s==p[::-1]))
                need(C3(s,True)>=price(n,True))
        if n>=4:need(price(n,True)<2*price(n-1,True))
        if n>=5:need(k<2*price(n-1))
    return top
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        print(n,price(n),price(n,True),test(n)['3-False'])
