"""Integer and rational audits of all numerical cuts in the induction."""
from payload import *
from gap import c,g,threshold
from fractions import Fraction as Q
def W2(m):
    return g(m+1)
def pairs(m):
    # One forbidden pair, p a third position; c(m+1) suffices.
    if m in (3,4):
        first=[c(m)+c(m-1)]
    else:
        first=[2*B(m-1), B(m)+B(m-3),
               B(m-1)+B(m-4)+min(3*B(m-3),4*B(m-4))]
        if m>=6:need(3*B(m-6)>=B(m-4))
    need(min(first)>=c(m+1),m,first)
    if m<5:return [m,first]
    s=m-5
    z=[3*c(m-3),3*B(m-4)]
    if s:z.append(9*B(s-1))
    if s>=2:
        z.extend([16*B(s-2),3*min(4*B(s-2),3*B(s-1))+6*B(max(0,s-3))])
    partial=2*min(3*B(s),4*B(max(0,s-1)))+B(max(0,s-1))
    second=[c(m)+c(m-3),B(m-1)+2*B(m-4),g(m)+partial,g(m)+min(z)]
    need(min(second)>=W2(m),m,second,W2(m))
    return [m,first,second,W2(m)]
def simple(n):
    if n<4:return []
    a=[B(n)+B(n-1)+B(max(1,n-3))]
    if n>=5:a.append(B(n)+4*B(n-3))
    if n>=6:a.append(B(n)+7*B(n-4))
    return a
def star(n):
    need(n>=8)
    return B(n)+B(n-2)+c(n-2)+W2(n-3)
def high(n):
    a=simple(n)
    need(min(a)>=B(n+1))
    if n%3==2:
        need(min(a)+2*B(n-1)>=5*B(n-1))
    if n<8:return [n,a]
    t=5**(n//3-2)
    ur=B(n-4)+c(n-4)+g(n-4)
    u0=star(n)
    if n%3==0:
        need(n>=9 and u0==44*t and B(n+1)==45*t)
        # All ways to fail the stronger 26t fee at v present.
        need(min(simple(n-1)+[star(n-1)])>=26*t)
        need(B(n-1)==15*t and threshold(n-1)==Q(78,5)*t)
        need(threshold(n)+18*t==B(n+1))
        need(2*threshold(n-3)>=Q(52,5)*t)
        need(Q(52,5)**6*5**10 <=18**6*5**8)
        need(2*B(n-2)==18*t)
        # One isolated point, or the five-position exception.
        more=B(n-5)+B(n-6)
        need(10*t*(1+Q(16,25))+more>=18*t)
        need(Q(51,5)*t*(1+Q(12,17)*Q(4,5))+more>=18*t)
        need(Q(51,5)*Q(27,25)>=Q(52,5))
        need(10*(1+Q(20,25))>=18 and Q(51,5)*(1+Q(70,85))>=18)
    else:
        need(u0>=B(n+1))
    if n%3==2:
        t*=5
        # m=n-3.  Use the q=4 induction in the zero of the first link.
        next0=min(simple(n-1)+([star(n-1)]if n>=9 else []))
        need(2*B(n-2)==10*t)
        need(2*B(n-3)==6*t)
        need(Q(17*9,25)>=6)
        need(min(star(n)+2*(6*t+ur),B(n)+10*t+2*10*t)>=5*B(n-1))
        row=[next0+2*threshold(n-2),5*B(n-4),
             c(n-2)+2*c(n-4),W2(n-3)+2*g(n-4)]
        need(sum(row)>=5*B(n-1),n,row)
        return [n,a,u0,ur,row]
    return [n,a,u0,ur]
def low(n):
    # q=2 and q=4 goals when one of the sparse alternatives holds.
    for b in range(1,min(n,3)+1):
        cost=(2**b+1)*B(n-b)
        need(cost>=B(n+1))
    if n==1:return
    need(3*B(n-1)>=B(n+1))
    k=B(n)if n<6 else threshold(n)
    need(k+2*B(n-2)>=B(n+1))
    if n>=4:
        need(max(0,B(n+1)-k)**6*5**10<=18**6*5**(2*n-2))
    if n>=6:
        q=17*B(n-6)
        if n%3==0:
            need(q==17*5**(n//3-2))
            need((17+28)*B(n-6)==B(n+1))
        else:need(k+q>=B(n+1))
    if n%3==2 and n>=5:
        need(B(n)+6*B(n-2)>=5*B(n-1))
        target=2*B(n-2)
        need((5*B(n-1)-B(n))==3*target)
        need(target**6*5**10<=18**6*5**(2*n-2))
        if n>=8:need(17*B(n-6)>=target)
def formula(n):
    def lower(q):
        if n==2:return 2*q+1
        if q==1:return B(n)
        if q==2:return B(n+1)
        if q==3:return (B(n+1)+5*B(n-1))//2
        return (q+1)*B(n-1)
    for q in (1,2,3,4,5,17,256,2**128):
        need(lower(q)==value(n,q),n,q,lower(q),prices(n))
    need(min(r for k,r in prices(n).values())==B(n-1))
    need(n%3==2 or B(n+1)==3*B(n-1))
    if n>=5 and n%3==2:need(B(n+1)+5*B(n-1)==2*(B(n)+2*(2*B(n-2))))
    return [n,prices(n),[lower(q)for q in (1,2,3,4,256)]]
def audit():
    a=[];b=[];u=[]
    for n in range(1,212):
        low(n)
        z=formula(n)
        if n<=12:a.append(z)
        if n>=3:
            table=pairs(n)
            if n<=14:b.append(table)
        if n>=4:
            w=high(n)
            if n<=16:u.append(w)
        if n>=14:
            need(all(f(n+3)==5*f(n)for f in (B,c,g,threshold,W2,star)))
    return dict(formula=a,forbidden=b,tall=u)
if __name__=='__main__':print(audit()['tall'])
