"""First and second DISTINCT state counts with at most three writers.
The search allows all possible row spaces and no cap on bit count.
Every leaf at the first price is tested against EVERY one-bit extension.
"""
from pathlib import Path
import sys,time,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from profiles import clean
from binary import need,code,selected,Counter
from exact import as_cells,simulate
from stars import B
from loss import price

def canonical(n,H):
    m=[x for x in H if not any(y!=x and x&y==y for y in H)]
    return sorted(x.bit_count()for x in m)==[2]*[0,2,1][n%3]+[3]*((n-2*[0,2,1][n%3])//3) and sum(m)==(1<<n)-1
def threshold(n):
    return (27,46,78)[n%3]*5**(n//3-2)
def second(n,lamp):
    if n==7 and not lamp:return 46
    return (27,48,80)[n%3]*5**(n//3-2)
def decode(n,X,H):
    return [('x',x)for x in X]+[('o',h)for h in H]
def one(n,lamp,target=None,verbose=False):
    need(n>=6)
    if target is None:target=second(n,lamp)
    bottom=B(n);cut=threshold(n)
    N=1<<n;allbits=N-1
    ors=[u for u in range(1,N)if u.bit_count()in (2,3)]
    zeros=[sum(1<<s for s in range(N)if s&u==u)for u in ors]
    pre=[sum(1<<i for i,h in enumerate(ors)if x&h==h)for x in range(N)]
    bank={};stat=Counter();distinct=Counter()
    def store(X,H,fee):
        need(fee>=bottom and (fee>=cut or canonical(n,H)),n,lamp,fee,X,H)
        stat['witnesses']+=1
        if fee not in bank:bank[fee]=decode(n,X,H)
        distinct[fee]+=1
    for jx,(row,X,orbit)in enumerate(clean(n,3)):
        stat['orbits']+=1;stat['spaces']+=orbit
        if 1<<len(row)>target:continue
        if any(not any(m>>i&1 for m in row)for i in range(n)):
            need(1<<(n-1)>target)
            continue
        base=decode(n,X,[])
        bucket={}
        for x in range(N):
            z=code(base,x)
            bucket[z]=bucket.get(z,0)|1<<x
        ker=bucket[0]^1
        if lamp:items={pre[x]for x in selected(ker)}
        else:items={pre[x|1<<i]for x in selected(ker)for i in selected(allbits^x)}
        cases=[]
        for r in sorted(items,key=lambda x:(x.bit_count(),x)):
            if not any(r&h==h for h in cases):cases.append(r)
        hit=[sum(1<<i for i,a in enumerate(cases)if a>>j&1)for j in range(len(ors))]
        def visit(groups,todo,can,H):
            stat['nodes']+=1
            if not todo:
                store(X,H,len(groups))
                if len(groups)==bottom:
                    for h,side in zip(ors,zeros):
                        if h in H:continue
                        cost=len(groups)+sum(1 for g in groups if 0<g&side<g)
                        stat['extensions']+=1
                        if cost<=target:
                            store(X,H+[h],cost)
                return
            if len(groups)>=target:return
            row=0;best=len(ors)+1
            for i in selected(todo):
                s=cases[i]&can
                cost=s.bit_count()
                if not cost:return
                if cost<best:
                    row=s;best=cost
                    if cost==1:break
            for j in selected(row):
                can^=1<<j
                side=zeros[j]
                fields=[];k=len(groups)
                for g in groups:
                    a=g&side
                    if not a or g==a:fields.append(g)
                    else:
                        k+=1
                        if k>target:break
                        fields.append(a);fields.append(g^a)
                if k<=target:
                    need(len(fields)==k and k>len(groups))
                    visit(fields,todo&~hit[j],can,H+[ors[j]])
        visit(list(bucket.values()),(1<<len(cases))-1,(1<<len(ors))-1,[])
        if verbose and jx%100==0:print(n,lamp,jx,stat,dict(distinct),flush=True)
    need(min(bank)==bottom and (target<second(n,lamp)or sorted(bank)[:2]==[bottom,second(n,lamp)]),
            n,lamp,dict(distinct))
    for fee,rows in bank.items():
        need(len(set(code(rows,s)for s in range(N)))==fee)
        simulate(n,list(as_cells(rows)),lamp)
    return dict(n=n,lamp=lamp,prices=sorted(bank),plans=bank,statistics=dict(stat),leaves=dict(distinct))
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        for lamp in (True,False):
            t=time.monotonic();r=one(n,lamp)
            print(n,lamp,r['prices'],r['statistics'],round(time.monotonic()-t,2),flush=True)
