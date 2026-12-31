"""Unrestricted binary cells. Tests for a transversal and partial assignment.
Local bounds, not the exact optimum for arbitrary OR families.
"""
from stars import *
def down(x):
    v=x
    while True:
        yield v
        if not v:break
        v=(v-1)&x
def figures(n,H):
    full=(1<<n)-1
    col={}
    for s in range(full+1):
        # Think s = missing. Union of supports of zero OR cells.
        u=0
        for e in H:
            if e&s==e:u|=e
        col.setdefault(u,[]).append(s^u)
    fixed=adaptive=0
    # Xor injective for points varying on an independent outside set.
    # Choose such a free set separately after observing the OR vector.
    for u,xs in col.items():
        opt=0
        for b in col[0]:
            if b&u:continue
            k=sum(x&b==x for x in xs)
            opt=max(opt,k)
        adaptive+=opt
    for i in col[0]:
        t=i^full
        k=count(n,H,t)
        fixed=max(fixed,k)
        if not all(any(e&t==1<<j for e in H)for j in selected(t)):continue
        witnesses=[min(e for e in H if e&t==1<<j)for j in selected(t)]
        policy={next(selected(e&t)):e for e in witnesses}
        volume=0
        for u in down(t):
            required=0
            for j in selected(u):required|=policy[j]
            volume+=2**(n-(required|t).bit_count())
        prod=2**i.bit_count()*math.prod(1+Q(1,2**(e.bit_count()-1))for e in witnesses)
        need(k>=volume>=prod and k>=1<<t.bit_count())
    need(adaptive>=fixed)
    return fixed,adaptive
def verify():
    table=[]
    for n in range(1,5):
        edges=[x for x in range(1<<n)if x.bit_count()>=2]
        cases=0;flags=0
        for k in range(len(edges)+1):
            for h in combinations(edges,k):
                a,b=figures(n,h)
                cases+=1;flags+=a!=b
        table.append([n,cases,flags])
    examples=[]
    for n,h in [(5,[7,11,28]),(6,[39,30,57]),(7,[85,102,51,120,45,30,75])]:
        a,b=figures(n,h)
        examples.append([n,h,a,b,B(n)])
    need(examples[1][2:]==[24,26,25]and examples[2][2:]==[43,52,45])
    return dict(small=table,samples=examples)
if __name__=='__main__':print(verify())
