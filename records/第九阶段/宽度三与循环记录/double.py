"""Price of two restricted axes and one axis retaining a standard pattern."""
from thin import *
def two():
    for (a,b,c),(d,e,f) in product(sorted(SIG),repeat=2):
        if d==a and canlink(a,b,c,e,f):
            yield ((a,)*4,(b,e)*2,(c,f)*2)
def row(i,p,w,R):
    f=d=0
    for j in R:
        h,k,_=forbidden(p,w,i,j)
        f+=cell(i>=4,j>=4,h,k)
        d+=int(j>=4 and bool(h))
    return f,d
def features(t):
    (a,b,c)=tuple(axes(*t))
    ys=sum(row(i,*c,ALL)[0]for i in SHORT)
    prices=[]
    for i in SHORT:
        fy,v=row(i,*a,SHORT)
        fz,w=row(i,*b,ALL)
        prices.append((v,w,fy,fz))
    return ys,prices
def charge(ys,rows,extra=(4,),mark=41,mix=43,slack=45):
    return mix*min(ys,slack)+sum(50*v+mark*w if n not in extra else -29+21*f+50*g for n,(v,w,f,g)in enumerate(rows))
def verify():
    data=[(features(t),t)for t in two()]
    u,t=min((charge(*s),t)for s,t in data)
    v,g=min((2*charge(*s,extra=(),mix=19),t)for s,t in data)
    demand(len(data)==5576 and (u,v)==(974,1186),'one-endpoint comparison')
    base=48*2550+3*2500
    return dict(rows=len(data),base=base,three=48*2595+3*2500,minima=[u,v],
                lower=[base+u,base+v],witnesses=[t,g])

if __name__=="__main__":
    print(verify())
