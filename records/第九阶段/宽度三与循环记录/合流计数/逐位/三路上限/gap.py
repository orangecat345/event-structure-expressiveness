"""Exact rational checks and independent small verifications for the gap."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod,ceil,factorial
from tiers import need,selected,canonical,threshold,B,price,code,as_cells,simulate,Counter
from loss import fee,choices
from stars import token

def c(m):
    if m<2:raise ValueError(m)
    return min([2*B(m-2)]+([B(m-1)+B(m-4)]if m>=4 else[]))
def g(m):
    if m<4:raise ValueError(m)
    return min([2*c(m-2)]+([c(m-1)+c(m-4)]if m>=6 else[])+([B(m-2)+2*B(m-5)]if m>=5 else[]))
def tables():
    out=[];near=[]
    need(c(3)==B(2)+B(0) and g(4)<=B(2)+2 and g(5)<=c(4)+c(2))
    for n in range(7,208):
        u=threshold(n);r=threshold(n-1);m=n-3
        t=threshold(m)if n%3==0 else B(m)
        a=[r+B(n-2)+B(n-4),r+7*B(n-5),r+4*B(n-4),r+t+c(m)+g(m)]
        need(min(a)>=u==a[-1])
        need(t<=2*B(m-1) and B(n)<u and 25**3*u**3<=27**3*5**n)
        need(g(m+3)==5*g(m)and c(m+3)==5*c(m))
        if n<13:out.append([n,u,*a])
        # Optimal partition after deletion. Cases from section 4.
        Q0=B(n-1)
        overlap=Q0+(4*B(n-4)if n%3==1 else B(n-2))+B(n-4)
        l=[3]*((n-1-2*[0,2,1][(n-1)%3])//3)+[2]*[0,2,1][(n-1)%3]
        terms=[overlap]
        for x,y in sorted(set(combinations(l,2))):
            gain=(14 if (x,y)==(3,3)else 2**(x+y-2))
            terms.append(Q0+gain*B(n-1-x-y)+B(n-4)+B(n-5))
        terms.extend([Q(51,25)*Q0,Q(277,125)*Q0,Q(46,25)*Q0])
        need(all(h>=u for h in terms))
        if n<10:near.append([n,l,*map(str,terms)])
    return dict(branch=out,partition=near,forbidden=[[m,c(m),g(m)if m>=4 else None]for m in range(2,13)])
def factors():
    # Sixth powers compare the prices without irrational arithmetic.
    tags=[(1,Q(1)),(4,Q(3,4)),(6,Q(5,8)),(6,Q(11,16)),(9,Q(1,2)),(14,Q(47,128))]
    ratios=[Q(2**(m*3),5**m)*v**6 for m,v in tags]
    need(all(x>=1 for x in ratios)and all(ratios[i]>=Q(27,25)**6 for i in (0,3,5)))
    need(token(3,(3,3))==tags[4] and token(3,(3,3,3))==tags[5])
    bad=[]
    for n in range(7,20):
        for v in choices(n):
            if ceil(fee(n,*v))<threshold(n):bad.append([n,v,str(fee(n,*v))])
    need([(n,v)for n,v,x in bad]==[(7,(2,1,0,0)),(8,(0,0,0,1)),(8,(4,0,0,0)),(10,(5,0,0,0))])
    for k,z in [(2,Q(3)),(3,Q(23,4)),(8,Q(94)),(11,Q(512)),(1,Q(2))]:
        for n in range(6,9):need(z*threshold(n)>=threshold(n+k))
    return dict(sixth=list(map(str,ratios)),exceptions=bad)
def groups(n):
    # Enumerate each unordered partition into triples once.
    def generate(S):
        if not S:
            yield []
            return
        s=S[0]
        for a,b in combinations(S[1:],2):
            for q in generate([x for x in S[1:]if x not in (a,b)]):
                yield [(s,a,b)]+q
    return generate(list(range(n)))
def board(g,centres):
    rows=[]
    for z,head in zip(g,centres):
        rows.extend(('x',(1<<head)|(1<<j))for j in z if j!=head)
        rows.append(('o',sum(1<<j for j in z)))
    return rows
def build(n,second=False):
    need(n%3==0 and n>=3 and (not second or n>=6))
    r=[]
    if second:
        for s in (3,12,48):r.extend([('x',s),('o',s)])
    a=6 if second else 0
    for i in range(a,n,3):
        r.extend([('x',3<<i),('x',6<<i),('o',7<<i)])
    return r
def classify(n,rows):
    # Read the triple wiring back up to constants and repeated rows.
    if n<3 or n%3 or any(t not in ('x','o')or v<0 or v>=1<<n or v.bit_count()>3 for t,v in rows):
        return False
    H=sorted({v for t,v in rows if t=='o' and v.bit_count()>1})
    X={v for t,v in rows if v and(t=='x'or v.bit_count()==1)}
    return (len(H)==n//3 and all(h.bit_count()==3 for h in H)and canonical(n,H)
            and all(x.bit_count()==2 and any(x&h==x for h in H)for x in X)
            and all(sum(x&h==x for x in X)>=2 for h in H))
def wiring():
    p=[]
    for n in (6,9,12):
        for alt in (False,True):
            r=build(n,alt)
            need(classify(n,r)==(not alt))
            for lamp in (False,True):
                z=simulate(n,list(as_cells(r)),lamp)
                need(z['states']==(threshold(n)if alt else B(n)))
            p.append([n,alt,z['states'],r])
    changes=Counter();plans=set()
    count=0
    for g0 in groups(6):
        count+=1
        for centres in product(*g0):
            v=board(g0,centres)
            need(classify(6,v)and len(v)==6)
            key=tuple(sorted(v));need(key not in plans);plans.add(key)
            z=simulate(6,list(as_cells(v)),True);need(z['states']==25)
            for t in ('o','x'):
                for h in range(64):
                    if h.bit_count()>3:continue
                    w=v+[(t,h)]
                    k=len({code(w,s)for s in range(64)})
                    changes[t,k]+=1
                    need((k==25)==classify(6,w)and k!=26)
    need(count==10 and len(plans)==90)
    return dict(examples=p,partitions=count,trees=len(plans),adding=[[t,k,v]for (t,k),v in sorted(changes.items())])
def small():
    # A non-minimal 5-way circuit can have a distinct redundant OR.
    x=[('x',19),('x',13),('o',12),('o',18)]
    scores=[simulate(5,list(as_cells(x+q)))['states'] for q in ([],[('o',19)])]
    need(scores==[14,14])
    return dict(rows=x,added=19,prices=scores)
if __name__=='__main__':
    print(tables());print(factors());print(small());print(wiring())
