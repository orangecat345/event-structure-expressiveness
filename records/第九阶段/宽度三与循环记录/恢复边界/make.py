"""Generate candidate slopes. Floating point is *not* evidence.
bounds.py independently verifies the resulting integer table.
"""
from pathlib import Path
import math,lzma,sys,argparse
from math import log,log1p,exp
INT=10**14
E=Path(__file__).resolve().parent/'evidence'
def h(t):return log1p(t)+t*log1p(1/t)
def slope(y):return log(2-2*y)
def make(n=30000,top=7,bottom=10,j0=16,side=1,quiet=True):
    step=top/(bottom*n*n)
    def x(j):return j*j*step
    p=0;v=log(2);y=0
    scores={m:(-1,)for m in range(1,9)}
    rows=[]
    for j in range(j0,n+1):
        b=x(j)
        a=x(j-1)if j>j0 else 0
        dx=b-a
        # P = p+width*(v+s(y))/2, except on the constant initial piece.
        if j==j0:
            c,d=(b*log(2),0.)if side==1 else (0.,b)
        else:c,d=p+dx*v/2,dx/2
        left=y;right=.5
        for _ in range(47):
            t=(left+right)/2
            if h(b*t)<c+d*slope(t)-side*1.6*step:left=t
            else:right=t
        u=round(left*INT)
        w=u/INT;s=slope(w)
        q=c+d*s
        if j>j0:
            k=(v-s)/dx
            if side==1:assert (w+b*k)**2<=2*y,(j,w,y,b,k)
            else:assert k*a*(1+2*log1p(1/(a*y)))<=2,(j,w,y,b,k)
        if not quiet:
            for m in scores:
                if side>0:z=(m*exp(b*s-q)+exp(-s),j,w,b,q-b*s)
                else:
                    g=(v+s)/2 if j>j0 else s
                    z=(m*exp(a*g-p)+(exp(-v)+exp(-s))/2 if j>j0 else m+exp(-s),j,w,a,p-a*g)
                scores[m]=max(scores[m],z)
        y=w;v=s;p=q
        rows.append(u)
    if side>0:assert s>y*log1p(1/(x(n)*y))
    if not quiet:print(n,side,scores[2],scores[3],scores[4][0],scores[1][0],'tail',1+2*exp(-q))
    return rows
def table(n=30000,top=7,bottom=10,start=16,quiet=True):
    plus=make(n,top,bottom,start,1,quiet)
    minus=make(n,top,bottom,start,-1,quiet)
    header=' '.join(map(str,[n,top,bottom,start,INT]))+'\n'
    return (header+''.join(f'{p} {q}\n'for p,q in zip(plus,minus,strict=True))).encode('ascii')
if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--save',action='store_true')
    a.add_argument('--rows',type=int,default=30000)
    x=a.parse_args()
    z=table(n=x.rows,quiet=False)
    if x.save:(E/'slopes.txt.xz').write_bytes(lzma.compress(z))
