"""Second pass. Direct Decimal logs and exponentials, actual chord factors.
Diagnostic; the rigorous inequalities are checked in bounds.py.
"""
from decimal import Decimal as D,localcontext
from pathlib import Path
import lzma
def sweep(path):
    with localcontext()as c:
        c.prec=35
        z=iter(lzma.decompress(path.read_bytes()).decode().splitlines())
        n,t,d,k,q=map(int,next(z).split())
        A=B=D(0)
        old=None
        best=[(D(0),0)]*4;limit=best.copy()
        slack=[D(9999)]*2
        for j,line in enumerate(z,k):
            x=D(t*j*j)/D(d*n*n)
            vals=[D(s)/D(q)for s in line.split()]
            s,v=[(2-2*y).ln()for y in vals]
            if old is None:
                A=x*D(2).ln();B=x*v
                alpha=v;beta=D(0)
            else:
                u,a,b=old
                alpha=(b+v)/2
                beta=B-u*alpha
                A+=(x-u)*(a+s)/2;B+=(x-u)*alpha
                assert a>=s and b>=v
            for i,y in enumerate(vals):
                a=x*y
                H=(1+a)*(1+a).ln()-a*a.ln()
                gap=A-H if i==0 else H-B
                if old:
                    gap-=(x-old[0])**2/(4*old[0])
                slack[i]=min(gap,slack[i])
                assert gap>0
            h=(x*s-A).exp();w=(-s).exp()
            r=(-beta).exp();o=(-alpha).exp()
            for m in range(1,5):
                best[m-1]=max(best[m-1],(h*m+w,j))
                limit[m-1]=max(limit[m-1],(r*m+o,j))
            old=x,s,v
        assert j==n
        for m in range(1,5):
            limit[m-1]=max(limit[m-1],(m*(-B).exp()+1,n+1))
        assert s>vals[0]*(1+1/(x*vals[0])).ln()
        return dict(minimum=[str(g.quantize(D('1e-19'))) for g in slack],
            tangents=[[str(v.quantize(D('1e-13'))),j]for v,j in best],
            ceilings=[[str(v.quantize(D('1e-13'))),j]for v,j in limit])
if __name__=='__main__':
    print(sweep(Path(__file__).resolve().parent/'evidence'/'slopes.txt.xz'))
