"""Exact rational barriers for the two scalar recovery inequalities.
Only integer arithmetic is used, including all logarithm bounds.
"""
from pathlib import Path
import lzma
from math import comb
E=Path(__file__).resolve().parent/'evidence'
S=10**24
DIGITS=10**8
# Each line of TARGETS gives simultaneous certified factors.
TARGETS={13494:{4:455443599},15657:{3:355768033},17600:{2:256276710,3:355714940},
         18500:{2:256301460,3:355652050},19346:{2:256309246,3:355569000},28067:{1:157581006}}
LIMITS={2:256309247,3:355768035,4:455443602}
def need(ok,*msg):
    if not ok:raise ValueError(*msg or ('failed inequality',))
def core(a,b):
    """Lower numerator for S*log(a/b) on [1,2], with error < 132."""
    need(b<=a<=2*b)
    z=S*(a-b)//(a+b);q=z
    v=z*z//S
    acc=0
    for k in range(1,52,2):
        acc+=2*q//k
        q=q*v//S
    return acc
TWO=core(2,1)
def lograt(a,b):
    need(a>0 and b>0,'invalid argument',a,b)
    if a<b:
        x,y=lograt(b,a)
        return -y,-x
    j=a.bit_length()-b.bit_length()
    if b<<j>a:j-=1
    v=core(a,b<<j)+TWO*j
    return v,v+132*(j+1)
def data(path=E/'slopes.txt.xz'):
    x=lzma.decompress(path.read_bytes()).splitlines()
    n,t,d,start,base=map(int,x[0].split())
    need(n>=start>=2 and min(t,d,base)>0 and len(x)==n-start+2,'length or scale')
    row=[list(map(int,b.split()))for b in x[1:]]
    need(all(len(q)==2 for q in row))
    return n,t,d,start,base,row
def check(bundle,limits=LIMITS,targets=TARGETS):
    n,t,d,start,base,row=bundle
    need(len(row)==n+1-start)
    R=d*n*n
    # x_j = t*j²/R, y_j = table/base and s_j = ln(2-2*y_j).
    # Accumulate lower and upper bounds for 2RS times the integral P.
    lines={}
    margin={m:None for m in limits}
    def upper(j,intercept2,v,w):
        # A chord below Pminus with intercept >= intercept2/(2RS).
        # exp(-s_chord) is <= the arithmetic mean of the endpoint rates.
        u=base*(2*base-v-w);l=4*(base-v)*(base-w)
        for m,c in limits.items():
            a=c*l-DIGITS*u
            need(a>0)
            rhs=lograt(m*l*DIGITS,a)[1]
            gap=intercept2-2*R*rhs
            need(gap>0,'method ceiling',j,m)
            if margin[m]is None or margin[m][0]>gap:margin[m]=[gap,j]
    def lower(j,intercept2,y):
        # A tangent above Pplus. Include all m in a row simultaneously.
        if j not in targets:return
        line=lines[j]={}
        for m,c in targets[j].items():
            l=2*(base-y)
            a=c*l-DIGITS*base
            need(a>0)
            gap=2*R*lograt(m*l*DIGITS,a)[0]-intercept2
            need(gap>0,'system lower',j,m)
            line[m]=[c,gap]
    # Endpoint safety margin 5/4 times t/R. It dominates the interpolation
    # error dx²/(4*x_left) at every actual curved piece.
    M=5*t*S//2
    for side in [0,1]:
        pl=ph=0
        for j,cell in enumerate(row,start):
            y=cell[side]
            need(0<2*y<base,'bad fraction',side,j)
            B=j*j*t
            l,h=lograt(2*(base-y),base)
            # Compute h(theta) = log(1+theta)+theta*log(1+1/theta).
            num=B*y;den=R*base
            f,g=lograt(den+num,den);phi,psi=lograt(den+num,num)
            if j==start:
                if not side:
                    pl,ph=2*B*TWO,2*B*(TWO+132)
                else:
                    pl,ph=2*B*l,2*B*h
                    upper(j,0,y,y)
            else:
                D=B-A
                need(prev<=y and l<=v,'slope order',side,j)
                # Upper bound on absolute slope of the affine derivative:
                # k <= delta * R / (S*D).
                delta=w-l
                need(D*D*S<=2*M*A,'interpolation margin',j)
                if not side:
                    need((y*S*D+base*B*delta)**2<=2*prev*base*(S*D)**2,'upper curvature',j)
                else:
                    need(delta*A*(S+2*oldpsi)<=2*S*S*D,'lower curvature',j)
                    upper(j,pl-A*(h+w),prev,y)
                pl+=D*(l+v);ph+=D*(h+w)
            if not side:
                need((pl-M)*base>=2*(den*g+num*psi),'upper endpoint',j)
                lower(j,ph-2*B*l,y)
            else:need((ph+M)*base<=2*(den*f+num*phi),'lower endpoint',j)
            A,prev,v,w,oldpsi=B,y,l,h,psi
        if not side:
            need(l*base>=y*psi,'tail slope')
        else:
            for m,c in limits.items():
                need(c>DIGITS and pl>2*R*lograt(m*DIGITS,c-DIGITS)[1],'tail ceiling',m)
    need(set(targets)==set(lines))
    return dict(overall=limits,closest=margin,lines=lines,scale=2*R*S,segments=n-start+1)
if __name__=='__main__':
    print(check(data()))
