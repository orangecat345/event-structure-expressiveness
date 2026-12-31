"""Three coupled copies, one named fork in X, two linked endpoints in Y,Z."""
from strength import *
from itertools import product

def enumerate_one():
    # A single X, and the vier rows a,b of XY, c,d of XZ, p,q,r,s of YZ.
    nb=defaultdict(list)
    for x,y,z in sorted(SIG):nb[x,y].append(z)
    for a,c in nb:
        for b,d in nb:
            if not ((b,c) in nb and (a,d) in nb):continue
            for p,q,r,s in product(nb[a,c],nb[a,d],nb[b,c],nb[b,d]):
                if (canlink(a,c,p,d,q) and canlink(b,c,r,d,s)
                    and canlink(c,a,trans(p),b,trans(r)) and canlink(d,a,trans(q),b,trans(s))):
                    yield ((a,b),(c,d),(p,q,r,s))
@lru_cache(None)
def countrow(p,weak):
    rows=[]
    for sign in BITS:
        # The two terminals, or a predecessor with a protected central point.
        no=yes=D=0
        for k in range(10):
            u=v=0
            for y,t,j in B[k]:
                t0=bit(sign,t)
                if not t0&p[y]:
                    if not t0&weak[y]: v|=bit(0,j)
                    else:u|=bit(0,j)
            no+=cell(False,k>=4,u,v)
            yes+=cell(True,k>=4,u,v)
            D+=int(k>=4 and (u|v)!=0)
        rows.extend([no,yes,D])
    return rows
def coeff(a,b,c):
    # Compute maximum possible projected colour sets at fixed third endpoint.
    v=tuple(avail(a[i],b[0],c[2*i],b[1],c[2*i+1])for i in BITS)
    w=tuple(weakmask(c[2*i+j],trans(a[i]),trans(b[j])) for i,j in CORNERS)
    return countrow(a,v), adjusted(c,w)[0]
def feature(a,b,c):
    f,h=coeff(a,b,c)
    g,_=coeff(b,a,transpose(c))
    return tuple(x+y for x,y in zip(f,g))+(h,)
def aggregate():
    scores=Counter()
    example={}
    for t in enumerate_one():
        k=feature(*t)
        scores[k]+=1
        example.setdefault(k,t)
    return scores,example
def measure(k,protect=(0,0),iso=43,low=2,high=1):
    no,yes,d,NO,YES,D,h=k
    x,y=protect
    return 2*(iso*min(50,h)+21*max(0,h-50))+40*((1+low)*d+(1+high)*D)+50*((1+low-x)*no+x*yes+(1+high-y)*NO+y*YES)
if __name__=='__main__':
    hist,ex=aggregate()
    print(len(hist),sum(hist.values()))
    for p in product((0,1,2),(0,1)):
        v,k=min((measure(k,p)/2,k)for k in hist)
        print(p,v,k,ex[k])
