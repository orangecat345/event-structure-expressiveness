"""Integer bounds on the number of erased-order cycle states.
Prices count reachable codes, not gate count. All nominal copies
expose T and F only. Arguments are signed affine generators as in
the companion monodromy program or just counts of the two families."""
from fractions import Fraction
from itertools import product,combinations_with_replacement,permutations
from pathlib import Path
import sys,json
from functools import lru_cache
from argparse import ArgumentParser
from math import prod
BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE.parent),str(BASE.parent/'换份作用')]
from basis import need
import monodromy

# Maximum #active classes of the selected chart, for the indicated number of
# class representatives (including 7 distinct registration-only positions).
A={53:8}
B={58:5,59:11,60:15,61:20,62:24,63:27,64:31,65:34}

def configurations(p,limits):
    """All pessimistic triples (m,z,2*lambda) after peeling.
    r=m-48 gives the excess over a packing, h caps the omitted classes."""
    need(p in (52,57),'local price')
    for m in range(p+1,89):
        for h in range(m-p+1,m-47):
            z=max(21,48-2*(m-48)+h,m-limits.get(m,m))
            ell=max(102,2*(m-h),2*z)
            need(0<=2*z<=ell<2*m,'invalid profile')
            yield (m,z,ell)

def order(t):
    m,z,u=t
    return Fraction(2*z-u,2*m-u)

def product_step(t,v):
    c,l=v
    m,z,u=t
    return 2*z*c+2*(m-z)*l,u*l

def count(types):
    v=(1,1)
    for t in types:v=product_step(t,v)
    return v
def repeated(t,q):
    m,z,u=t
    a=2*z
    return u**q+(2*m-u)*sum(a**k*u**(q-1-k)for k in range(q))

def reduced(p,limits):
    # A smaller triple provably only reduces the estimate in any fixed order.
    # Taking the maximum over orders preserves this fact.
    allrows=sorted(set(configurations(p,limits)))
    small=[]
    for x in allrows:
        if not any(all(a<=b for a,b in zip(y,x))for y in small):small.append(x)
    return small

def frontier(rows):
    # Smaller first AND second component dominates for all later blocks.
    best=None;res=[]
    for t in sorted(rows):
        if best is None or t[1]<best:res.append(t);best=t[1]
    return res

def grid(q,G,Bad,trace=False):
    """Minimum of the best order over all multisets. Unbounded knapsack by
    type, pruning only within one prefix and the same pair of counts."""
    need(type(q)is int and q>=0,'size')
    D={(i,j):[]for i in range(q+1)for j in range(q-i+1)}
    D[0,0]=[(1,1)]
    rows=sorted([(t,1,0)for t in G]+[(t,0,1)for t in Bad],key=lambda x:order(x[0]))
    for t,g,b in rows:
        for (i,j),vals in D.items():
            if i<g or j<b:continue
            more=[product_step(t,v)for v in D[i-g,j-b]]
            if more:D[i,j]=frontier(vals+more)
    if trace:print('width',max(map(len,D.values())),len(rows),sum(map(len,D.values())))
    return {x:v[0][0]for x,v in D.items()if v}

def peeled(D,i,j):
    return min(D[a,b]*104**(i-a)*114**(j-b)for a in range(i+1)for b in range(j+1))
LIMIT=32
@lru_cache(None)
def data():
    return grid(LIMIT,reduced(52,A),reduced(57,B))

def bounds(n,b):
    need(type(n)is int and type(b)is int and 1<=n<=512 and 0<=b<=n,'1..512 copies and valid bad count')
    g=n-b
    D=data()
    top=52**g*57**b
    cheap=52**n
    sharp=None
    # A restriction keeps the axial kernel. It may lose some diagonals, which
    # only strengthens the lower bound. Symmetries need not preserve a slice.
    if n<=LIMIT:
        raw=peeled(D,g,b)
        low=(raw+(1<<n)-1)>>n
        sharp=all(D[i,j]>104**i*114**j for i in range(g+1)for j in range(b+1)if i+j)
    else:
        low=0
    # Reattach unrestricted axes, with upward rounding after each multiplier.
    for i in range(min(n,LIMIT)+1):
        for j in range(max(0,i-g),min(b,i)+1):
            cost=(peeled(D,i-j,j)+(1<<i)-1)>>i
            for _ in range(n-i):cost=51*cost
            low=max(cost,low)
    need(low<=top and (not sharp or low==top),'inconsistent interval')
    return dict(copies=n,rotating=b,low=low,high=top,bits=[(low-1).bit_length(),(top-1).bit_length()],
                budget=cheap,result='fits'if top<=cheap else 'exceeds'if low>cheap else 'open',
                exact=(low==top),product_forced=True if sharp else None)

def solve(request):
    need(type(request)is dict and set(request)=={'copies','generators'},'request')
    n=request['copies']
    need(type(n)is int and 1<=n<=512,'copies')
    out=monodromy.solve(n,request['generators'])
    return dict(**out,price=bounds(n,out['bad']))

def sample(n,b,permute=False):
    need(0<=b<=n and (not permute or n-b>=3),'example')
    p=list(range(n))
    if permute:p[:3]=[2,0,1]
    return dict(copies=n,generators=[dict(perm=p,sign=[1]*n,shift=[0]*(n-b)+[1]*b)])

def examples():
    return [dict(task=t,outcome=solve(t)) for t in (sample(4,1),sample(4,2),
                      sample(7,0,True),sample(7,1,True))]

def report(n):
    return [bounds(n,b)for b in range(n+1)]

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument('--file',type=Path,help='signed affine generators in JSON')
    mode.add_argument('--copies',type=int,help='table by number of obstructed coordinates, maximum 32')
    mode.add_argument('--counts',nargs=2,type=int,metavar=('Q','D'),help='total and obstructed axes')
    arg=ap.parse_args()
    if arg.file:out=solve(json.loads(arg.file.read_text(encoding='utf-8-sig')))
    elif arg.copies is not None:
        need(1<=arg.copies<=LIMIT,'copies table is limited to 32, use --counts for larger q')
        out=report(arg.copies)
    elif arg.counts:out=bounds(*arg.counts)
    else:out=examples()
    print(json.dumps(out,indent=2))
