"""Two evaluations of a separation-count relaxation, at small finite powers."""
from itertools import product

BASE=[(9,9),(11,8),(13,7),(15,6),(17,5),(19,4)]
# Extra rows are conditional on the five wider rectangles and on a
# counterexample with < 243 codes. They apply to origin faces only.
ORIGIN=[(14,8),(16,7),(17,6),(19,5),(21,4)]


def frontier(rows):
    lowest={}
    for k,w in rows:
        lowest[k]=min(w,lowest.get(k,w))
    h=None
    for k,w in sorted(lowest.items()):
        if h is None or w<h:
            yield k,w
            h=w


def direct(P,B):
    def rows():
        for (e,p),(d,q),(f,s) in product(B,P,P):
            j=q+max(p,q,s)
            for u in range(max(p,(f+1)//2),max(2*p,(p+f+1)//2)+1):
                yield max(e,d,f)+d+u,j+max(0,2*p-u,p+f-2*u)
    return list(frontier(rows()))


def inverse(P,B):
    # Fix a cap on the *resulting* clique, then solve each required
    # inequality for the smallest possible number of outside codes.
    def rows():
        for w in range(P[-1][1]*2,max(P[0][1],B[0][1])*3+1):
            best=None
            for e,p in B:
                for d,q in P:
                    for f,s in P:
                        rem=w-q-max(p,q,s)
                        if rem<0:continue
                        u=max(p,(f+1)//2,2*p-rem,(p+f-rem+1)//2)
                        k=max(e,d,f)+d+u
                        best=k if best is None else min(k,best)
            if best is not None:yield best,w
    return list(frontier(rows()))


def check(extended=False):
    P=BASE
    B=ORIGIN if extended else BASE
    for n in [3,4]:
        R=direct(P,B)
        assert R==inverse(P,B)
        print('origin' if extended else 'basic','n',n,'minimum cost',R[0][0],
              'separation at that cost >=',R[0][1], 'sum >=',min(k+w for k,w in R))
        if extended:P=direct(P,P)
        else:P=R
        B=R
    a=P[0][0]
    lower=a+min(e+max(p,(a+1)//2) for e,p in B)
    assert lower==(223 if extended else 221)
    print('five-copy lower',lower,'upper',3**5)


if __name__=='__main__':
    check()
    check(True)
