"""Re-label every test table independently. For a positive control,
retain every genuine split of a balanced 5D distance-two code.
"""
from bench import *
from itertools import combinations,product
from collections import Counter
from common import final
def rows(data):
    z=data.splitlines()
    header=z[0].split()
    need(header[0]==b'I'and int(header[1])==len(z)-1)
    n,classes,appended,keys=map(int,header[1:])
    ans=[];counts=[0]*8
    for i,l in enumerate(z[1:]):
        q=l.split()
        need(q[0]==b'S'and int(q[1])==i)
        v=list(map(int,q[2:10]))
        a,b,c,d,e,f,g,h=v
        need(a>=48 and b>=c>=0 and d>=0 and e>=f>=g>=h>=0)
        r=[int(x,16)for x in q[10:]]
        need(len(r)==h and r==sorted(set(r)))
        need(all(0<x<1<<38 and 18<=x.bit_count()<=20 and ((1<<38)-1)^x in r for x in r))
        ans.append(r);counts=[x+y for x,y in zip(counts,v)]
    return dict(base=n,classes=classes,additions=appended,distinct=keys,counts=counts,
                accepted=sum(bool(x)for x in ans)),ans
def words(seed):
    # Fourth-coordinate permutation is linear on pairs of bits.
    # Adding the same two-bit word to the first four positions
    # permutes each position of the resulting 5-word orbit.
    xor=(0,2,3,1)
    d=[]
    for x,y,z in random.Random(seed).sample(list(product(range(4),repeat=3)),19):
        for t in range(4):d.append((t,x^t,y^t,z^t,x^y^t^xor[z^t]))
    need(len(set(d))==76)
    for i in range(5):
        need(set(Counter(w[i]for w in d).values())=={19})
    need(min(sum(a!=b for a,b in zip(x,y))for x,y in combinations(d,2))>=2)
    return d
def control(exe,seed):
    d=words(seed);masks=[];expect=[]
    for i in range(5):
        for pair in combinations(range(4),2):
            row=sorted((sum(a<<(2*j)for j,a in enumerate(w[:i]+w[i+1:])),w[i])for w in d if w[i]in pair)
            m=sum(1<<x for x,y in row);need(m.bit_count()==38)
            masks.append(m)
            expect.append(sum(1<<k for k,(x,y)in enumerate(row)if y==pair[0]))
    # run sends masks sorted, so keep duplicate masks in stable order.
    report,r=rows(run(exe,masks))
    for (_,u),a in zip(sorted(zip(masks,expect),key=lambda x:x[0]),r,strict=True):
        need(u in a and ((1<<38)-1)^u in a)
    return report
def relabel(exe,masks,ref):
    rng=random.Random(4181)
    def perm():return rng.sample(range(4),4)
    transformed={}
    for m,c in zip(masks,ref,strict=True):
        d=perm();p=[perm()for j in range(4)]
        seq=[sum(p[j][(i>>(2*d[j]))&3]<<(2*j)for j in range(4))for i in scores.O.L.bits(m)]
        n=sum(1<<x for x in seq);need(n not in transformed)
        index=sorted(range(38),key=lambda i:seq[i])
        transformed[n]=sorted(sum(((x>>i)&1)<<j for j,i in enumerate(index))for x in c)
    new=sorted(transformed)
    report,lines=rows(run(exe,new))
    for m,c in zip(new,lines,strict=True):need(c==transformed[m])
    return report
def final_cert(masks,data,write=False):
    r=final(masks,data)
    need(not r['open']and min(r['misses'])>=1)
    text=('\n'.join(r.pop('aligned'))+'\n').encode()
    file=E/'groups.txt'
    if write:file.write_bytes(text)
    need(file.read_bytes()==text)
    hist=Counter()
    for raw in text.splitlines():
        k,*v=(int(x,16)for x in raw.split())
        need(18<=k.bit_count()<=19 and v==sorted(set(v)))
        for a in v:need(scores.O.minimal(k|a))
        for l,m in combinations(v,2):
            freq=Counter((b&(l|m)).bit_count()for b in scores.O.B)
            need(freq[0]>0)
            hist[freq[0]]+=1
    need(hist==r['misses'])
    return r
