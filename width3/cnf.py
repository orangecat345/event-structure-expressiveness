"""Reduced X^3 reachability CNF, independent of the update-table enumerator."""
from itertools import combinations,product

# Local order: empty, b, d, c, da, ca, cb, cab=cba. Columns a,b,c,d.
TYPES=[(0,), (1,), (1,), (1,2), (0,2), (0,1,2), (1,2), (0,1,2)]
ARCS=[(-1,1,3,2),(-1,)*4,(4,-1,-1,-1),(5,6,-1,-1),(-1,)*4,
      (-1,7,-1,-1),(7,-1,-1,-1),(-1,)*4]
CORNERS=list(product(range(2),repeat=3))
H=sorted(product(range(8),repeat=3),key=lambda h:(sum([0,1,1,1,2,2,2,3][q] for q in h),h))


class Cnf:
    def __init__(self,path):
        self.out=path.open('w',encoding='ascii',newline='\n')
        self.out.write(' '*60+'\n')
        self.keys={}
        self.size=0

    def var(self,*key):
        return self.keys.setdefault(key,len(self.keys)+1)

    def add(self,*lits):
        self.out.write(' '.join(map(str,lits))+' 0\n')
        self.size+=1

    def finish(self):
        self.out.seek(0)
        self.out.write('p cnf %d %d'%(len(self.keys),self.size))
        self.out.close()

    def lex(self,left,right,index):
        # Prefer true in the first differing position.
        prev=[]
        for j,(u,v) in enumerate(zip(left,right)):
            self.add(*prev,u,-v)
            if j+1==len(left):break
            same=self.var('lex',index,j)
            self.add(*prev,-u,-v,same)
            self.add(*prev,u,v,same)
            prev=[-same]

    def at_most(self,xs,k,index):
        if k>=len(xs):return
        def seen(t,b):return self.var('seen',index,t,b)
        for t,a in enumerate(xs,1):
            for b in range(1,min(k,t)+1):
                if b<t:self.add(-seen(t-1,b),seen(t,b))
                if b==1:self.add(-a,seen(t,b))
                else:self.add(-a,-seen(t-1,b-1),seen(t,b))
            if t>k:self.add(-a,-seen(t-1,k))


def construct(k,w,path):
    if k<8 or w<1:raise ValueError((k,w))
    c=Cnf(path)
    R=lambda h,q:c.var('R',h,q)
    M=lambda q,i,x:c.var('M',q,i,x)
    T=lambda q,e,j:c.var('T',q,e,j)
    labels=list(CORNERS)
    for q in range(k):
        for i in range(3):
            vs=[M(q,i,x) for x in range(3)]
            c.add(*vs)
            for x,y in combinations(vs,2):c.add(-x,-y)
            if q<len(labels):c.add(vs[labels[q][i]])
    for q,h in enumerate(CORNERS):c.add(R(tuple(2*x for x in h),q))
    # Execute the selected d events in increasing component order.
    for q,h in enumerate(CORNERS[1:],1):
        i=max(i for i,v in enumerate(h) if v)
        parent=CORNERS.index(h[:i]+(0,)+h[i+1:])
        c.add(T(parent,4*i+3,q))
    for q in range(8,k-1):
        def column(j):
            return [M(j,i,x) for i in range(3) for x in range(2)]+[R(h,j) for h in H]
        c.lex(column(q),column(q+1),q)
    allowed={}
    for h in H:
        opts=[q for q in range(k) if q>=len(labels) or all(labels[q][i] in TYPES[h[i]] for i in range(3))]
        allowed[h]=opts
        c.add(*(R(h,q) for q in opts))
        for q in range(k):
            if q not in opts:
                c.add(-R(h,q))
                continue
            if q>=len(labels):
                for i in range(3):
                    if len(TYPES[h[i]])<3:c.add(-R(h,q),*(M(q,i,x) for x in TYPES[h[i]]))
        c.at_most([R(h,q) for q in opts],w,h)
    for q,e in product(range(k),range(12)):
        dest=[T(q,e,j) for j in range(k)]
        c.add(*dest)
        for a,b in combinations(dest,2):c.add(-a,-b)
    for h in H:
        for i,v in enumerate(h):
            for a,d in enumerate(ARCS[v]):
                if d<0:continue
                t=h[:i]+(d,)+h[i+1:]
                for q in allowed[h]:
                    c.add(-R(h,q),*(T(q,4*i+a,j) for j in allowed[t]))
                    for j in allowed[t]:
                        c.add(-R(h,q),-T(q,4*i+a,j),R(t,j))
    c.finish()
    print('variables',len(c.keys),'clauses',c.size,flush=True)
    return c
