"""Fresh upper bound on the loss from complement merges. Uses exactly
the four shapes left after the exchange argument in 三进三出.md.
"""
from stars import *
from fan import grade
def price(n):
    return (1,1,2,3,7,14)[n]if n<=5 else B(n)
def upper(n):
    if n==4:return [('x',3),('x',13),('o',13),('o',14)]
    if n<=5:return network(n,3,False)
    return network(n,3,True)
def fee(n,p,q,r,s):
    a=Q(3,4)**p*Q(23,32)**q*Q(1,2)**r*Q(47,128)**s
    b=Q(1,2)**(p+q+1)*Q(1,4)**r*Q(5,32)**s
    return (1<<n)*(a-b)
def choices(n):
    for p in range(n//2+1):
        for q in range(n//3+1):
            for r in range(2*n//11+1):
                for s in range(n//8+1):
                    if 4*p+6*q+11*r+16*s<=2*n:yield p,q,r,s
def arithmetic():
    table=[];spare=[]
    for n in range(5,20):
        fs=[(fee(n,*x),x)for x in choices(n)]
        low=min(fs)
        need((4*low[0]).denominator==1)
        for v,x in fs:
            if math.ceil(v)<price(n):spare.append([n,x])
        table.append([n,len(fs),int(4*low[0]),4*price(n)])
    need(spare==[[6,(0,0,1,0)],[6,(3,0,0,0)],[7,(2,1,0,0)],
               [8,(0,0,0,1)],[8,(4,0,0,0)]],spare)
    for n in range(5,81):
        need(price(n-1)+B(n-2)+B(n-4)>=price(n))
        for x in (1,2,3,8,11):
            need(B(n+x)<=B(n)*B(x))
        if n>=7:need(price(n+3)==5*price(n))
    step=[]
    for k,a,b in [(2,Q(3,4),Q(1,2)),(3,Q(23,32),Q(1,2)),(8,Q(47,128),Q(5,32)),
                  (11,Q(1,2)**2,Q(1,4)**2),(1,Q(1),Q(1))]:
        need(a>=b and a*2**k>=B(k))
        step.append([k,str(a*2**k),str(b*2**k),B(k)])
    return dict(base=table,check=spare,step=step)
def build():
    A=[]
    for n in range(1,12):
        x=upper(n)
        a=grade(n,3,False,x)
        need(a[0]==price(n) and a[-1]<=3)
        A.append([n,a,x])
    return A
def validate(n,h):
    # An independent local check of the algebraic restriction on
    # complement merges for ANY transversal, including unoptimized ones.
    full=(1<<n)-1
    H=lambda v:tuple((k&v)==k for k in h)
    valid=set()
    for x in range(1,1<<n):
        if all(any(H(x|1<<i))for i in selected(full^x)):valid.add(x)
    t,_,_,lower=decompose(n,h)
    w=[x for x in range(1<<n)if all(
       any(r>>i&1 and r&x==r for r in h)for i in selected(t&x))]
    need(len(w)>=lower>=B(n))
    groups={}
    for x in w:groups.setdefault(H(x),[]).append(x)
    bad=0
    for g in groups.values():
        for x,y in combinations(g,2):
            if x^y not in valid:continue
            need(x^y==full^t and x&t==y&t and not any(
                r&(full^t)and x&r==r for r in h))
            bad+=1
    return bad
def local_test(n):
    a=[validate(n,h)for h in graphs(n)]
    return dict(networks=len(a),unhit_pairs=sum(a))
if __name__=='__main__':
    print(arithmetic());print(build()[:5])
    for n in map(int,sys.argv[1:]):print(n,local_test(n))
