"""Direct Boolean networks. No linear algebra in this finite audit.
Outputs are checked on an arrival with the same visible name and
on the all-arrived lamp. No preselected tree or grouping is used.
"""
from fan import *
def populations(n,degree=None,cap=25000000):
    size=1<<n
    full=size-1
    gates=[(op,x)for x in range(1,size)for op in (('x','o')if x.bit_count()>=2 else ('x',))]
    def read(op,x,z):
        m=x&z
        return int(bool(m))if op=='o'else m.bit_count()%2
    # Compare the only predecessor which should fire on i with every
    # distinct predecessor that still admits input i.
    edge=[(full^(1<<i),z)for i in range(n)for z in range(size)if not z>>i&1 and z!=full^(1<<i)]
    edge+= [(full,z)for z in range(full)]
    toggle=[];answer=[];foot=[]
    for op,x in gates:
        v=[read(op,x,z)for z in range(size)]
        answer.append(sum((v[a]!=v[b])<<i for i,(a,b)in enumerate(edge)))
        toggle.append(sum(1<<i for i,q in enumerate(v)if q))
        foot.append(x.bit_count())
    everything=(1<<len(gates))-1
    cover=[sum(((p>>j)&1)<<i for i,p in enumerate(answer))for j in range(len(edge))]
    covers=sorted(set(cover),key=int.bit_count)
    finals=sorted(set(cover[:len(edge)-full]),key=int.bit_count)
    pay=Counter()
    lookup={};freq=Counter()
    def check(keep,fee,width,once,twice,open_cells,lamp):
        freq['visits']+=1
        if freq['visits']>cap:raise ValueError('audit limit')
        if not keep:
            freq['hit']+=1
            states=[(1<<size)-1]
            for i in chosen:
                s=toggle[i]
                states=[y for x in states for y in (x&s,x&~s)if y]
            k=len(states)
            peak=2 if twice else (int(bool(once)))
            if degree is None:
                peak=max(sum(gates[j][1]>>i&1 for j in chosen)for i in range(n))
            pay[lamp,len(chosen)]+=1
            for w in range(max(1,width),n+1):
                key=(w,lamp)
                o=lookup.setdefault(key,{})
                if degree is None:
                    insert(o,(k,fee,peak),None)
                else:
                    insert(o,(k,),None)
            return
        # Only imposed constraints are the minimum-bit budget, or D<=2.
        if degree is None and len(chosen)==n-1+int(lamp):return
        few=len(gates)+1;row=0
        for a in keep:
            s=a&open_cells
            c=s.bit_count()
            if c<few:
                row=s;few=c
                if not c:return
                if c==1:break
        for j in selected(row):
            open_cells^=1<<j
            m=gates[j][1]
            if degree is not None and twice&m:continue
            chosen.append(j)
            check([a for a in keep if not a>>j&1],fee+foot[j],max(width,foot[j]),
                  once|m,twice|(once&m),open_cells,lamp)
            chosen.pop()
    chosen=[]
    for lamp in (False,True):
        # Infeasibility of shorter tables is also tested by this procedure.
        check(covers if lamp else finals,0,0,0,0,everything,lamp)
    for lamp in (False,True):
        for w in range(2,n+1):
            target={(z['K'],z['W'],z['D'])for z in frontier(n,w,lamp)} if degree is None else {(peak2(n,w,lamp),)}
            need(set(lookup.get((w,lamp),{}))==target,n,w,lamp,degree,target,lookup.get((w,lamp)))
    if degree is None:need(all(j==n-1+int(l)for l,j in pay))
    return dict(n=n,degree=degree,gates=len(gates),edge_pairs=len(edge),
                tally=dict(freq),fees=sorted([l,j,z]for (l,j),z in pay.items()))
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        for d in (None,2):print(populations(n,d),flush=True)
