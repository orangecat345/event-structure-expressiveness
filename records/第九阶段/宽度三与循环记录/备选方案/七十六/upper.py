"""Two-to-one expansion, small-support lower bounds, and equality types.
Everything here is integral. LP weights used in the certificate are checked
directly as nonnegative combinations of local counting inequalities.
"""
from pathlib import Path
from math import prod,factorial
from itertools import product,permutations,combinations,combinations_with_replacement
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as Q
E=Path(__file__).resolve().parent/'evidence'
D=range(4)
P=list(permutations(D))
pair=list(combinations('0123',2))
BANK=('00 11 22'.split(),'01 12 20'.split(),'02 10 21'.split(),['33'])
def need(b,*reason):
    if not b:raise ValueError(*reason or ('mismatch',))
def cards(n):
    return set((E/f'upper{n}.txt').read_text('ascii').split())
def text(words):
    return ''.join(v+'\n'for v in sorted(words)).encode('ascii')
def split(w):
    x=w[-2:]
    return w[:-2]+str(next(i for i,r in enumerate(BANK)if x in r))
def grow(deck):
    freq=Counter(x[-1]for x in deck)
    heavy=max(freq,key=lambda x:(freq[x],x))
    remaining=[x for x in '0123'if x!=heavy]
    slot={x:i for i,x in enumerate(remaining+[heavy])}
    out={v[:-1]+q for v in deck for q in BANK[slot[v[-1]]]}
    need(len(out)==3*len(deck)-2*freq[heavy])
    return out
def sales(words):
    w=sorted(words);n=len(w[0])
    need(len(w)==len(set(w))and all(len(q)==n and set(q)<=set('0123')for q in w))
    v=[[sum(1<<i for i,x in enumerate(w)if x[j]in p)for p in pair]for j in range(n)]
    def run(k,b):
        if k==n:
            yield b;return
        for u in v[k]:yield from run(k+1,u&b)
    hits=Counter();private=Counter()
    for x in run(0,(1<<len(w))-1):
        need(x)
        hits[x.bit_count()]+=1
        if x.bit_count()==1:private[w[x.bit_length()-1]]+=1
    need(sum(hits.values())==6**n)
    return [dict(hits),min(private[x]for x in w),max(private[x]for x in w)]
def expansion():
    d=cards(85);core={split(w)for w in d}
    need(len(core)==35 and text(d)==(E/'upper85.txt').read_bytes()
         and text(core)==(E/'upper35.txt').read_bytes() and grow(core)==d)
    need([sum(u[-1]==k for u in core)for k in '0123']==[6,9,10,10])
    need(len(set(q for r in BANK for q in r))==10)
    hist=Counter(sum(any(w[0]in a and w[1]in b for w in r)for r in BANK)for a,b in product(pair,repeat=2))
    need(min(hist)>=2 and sum(hist.values())==36)
    seq=[];results={}
    for n in range(4,12):
        q=len(core);big=max(Counter(x[-1]for x in core).values())
        if seq:need(big==seq[-1][1]-seq[-1][2])
        if n>5:need(q==2*seq[-1][1]+seq[-2][1])
        seq.append([n,q,big])
        if n<=7:results[n]=sales(core)
        if n<11:core=grow(core)
    need(results[5][0][1]==1860 and results[5][1:]==[17,36])
    return dict(decode=dict(hist),size=seq,coverage=results)
def bits(t):return [i for i in range(16)if t>>i&1]
@lru_cache(None)
def rules():
    a={(1<<i,1)for i in range(16)}
    for b,c,d in [(2,2,15),(2,3,25),(2,4,35),(3,3,38),(3,4,53)]:
        for k,l in [(b,c),(c,b)]:
            for x in combinations(D,k):
                for y in combinations(D,l):
                    a.add((sum(1<<(4*i+j)for i in x for j in y),d))
    return sorted(a)
def orbit(t):
    pts=[divmod(i,4)for i in bits(t)]
    for p in P:
        for q in P:
            yield sum(1<<(4*p[x]+q[y])for x,y in pts)
            yield sum(1<<(4*p[y]+q[x])for x,y in pts)
def forms():
    seen=set()
    for t in range(65536):
        if t in seen:continue
        seen.update(orbit(t))
        if all(t&v for v,d in rules()if d>1):yield t
    need(len(seen)==65536)
def show(t):return '/'.join(''.join('+'if t>>i&1 else '.'for i in range(j,j+4))for j in range(0,16,4))
def check_cert():
    table={}
    for raw in (E/'margins.txt').read_text('ascii').splitlines():
        v,b,q,*weights=map(int,raw.split())
        need(q>0 and v not in table and len(weights)%2==0)
        load=[0]*16;score=0;seen=set()
        for j,w in zip(weights[::2],weights[1::2]):
            need(0<=j<len(rules())and w>0 and j not in seen)
            seen.add(j);mask,d=rules()[j]
            need(v&mask)
            for i in bits(v&mask):load[i]+=w
            score+=d*w
        need(max(load)<=q and (score+q-1)//q==b)
        table[v]=b
    need(set(table)==set(forms()),len(table))
    lows={k:min(b for v,b in table.items()if v.bit_count()==k)for k in range(7,17)}
    need(all(k>=7 for k in map(int.bit_count,table)))
    best=[v for v,b in table.items()if v.bit_count()<=11 and b<=85]
    need(len(best)==1 and 34679 in set(orbit(best[0])) and table[best[0]]==85)
    return dict(shapes=len(table),prices=lows,by_size=dict(Counter(map(int.bit_count,table))),
                small=[[show(v),b]for v,b in table.items()if v.bit_count()<=13 and b<=85])

ABC=range(3)
A=[t for t in product(ABC,repeat=3)if sum(t)%3==0]
def latins():
    return [a for a in product(permutations(ABC),repeat=3)
            if all(len({r[i]for r in a})==3 for i in ABC)]
def roles():
    import sys
    sys.path.insert(0,str(E.parent.parent))
    import plans
    pool=defaultdict(set);cnt=0
    for m in plans.designs4():
        cnt+=1;d=m>>192
        if d.bit_count()!=10:continue
        triple=tuple(sorted(((m>>(64*i))&((1<<64)-1) for i in ABC),key=int.bit_count))
        need(tuple(map(int.bit_count,triple))==(6,9,10))
        pool[d].add(triple)
    need(cnt==165888 and len(pool)==768)
    for u in pool.values():
        need(len(u)==len({v[0] for v in u})==18)
        z=Counter((b,c)for a,b,c in u)
        need(len(z)==len({b for b,c in z})==len({c for b,c in z})==2 and set(z.values())=={9})
    return [cnt,len(pool),len(latins())]
def orbit3(points):
    # The three short cells can be permuted by permuting and transposing
    # the suffix grid. Translation has zero sum and coordinates can permute.
    return {tuple(sorted(tuple((x[i]+v[i])%3 for i in p)for x in points))
            for p in permutations(ABC)for v in A}
def library(points):
    corner={'333'};normal=set();ten={'333'}
    for x in product(ABC,repeat=3):
        (normal,corner,ten)[sum(x)%3].add(''.join(map(str,x)))
    cells={}
    for x in ABC:
        short={'3'*i+str(j)+'3'*(2-i)for i in ABC for j in ABC if j!=points[x][i]}
        for y in ABC:cells[str(x)+str(y)]=(short,normal,ten)[(y-x)%3]
    cells['33']=corner
    return {w+k for k,s in cells.items()for w in s}
def forms3():
    remaining=set(combinations_with_replacement(A,3));data=[];counts=0
    while remaining:
        t=min(remaining);c=orbit3(t)
        need(c<=remaining)
        remaining-=c
        size=len(c)*len(set(permutations(t)))
        counts+=size
        data.append((t,size))
    need(counts==729 and len(data)==9)
    return data
def holes(deck):
    return [len({(w[i],w[j])for w in deck})for i,j in combinations(range(5),2)]
def equality():
    n,m,k=roles()
    need(k==12)
    sizes=16*m*k*2
    ans=[];tot=0;signatures=set();different=set()
    for t,v in forms3():
        d=library(t)
        need(len(d)==85 and holes(d)[-1]==10 and min(holes(d)[:-1])>=14)
        hist,lo,hi=sales(d)
        signs=tuple(sorted(hist.items()))
        signatures.add(signs)
        count=sizes*v*10;tot+=count
        marg=[Counter(w[j]for w in d)for j in range(5)]
        cubic=sum(sum(marg[j][x]for j,x in enumerate(w))**3 for w in d)
        different.add((hist[2],cubic))
        ans.append([[''.join(map(str,q))for q in t],v,count,holes(d),hist,lo,hi,cubic])
    need(tot==2149908480 and len(different)==9)
    for u in product(A,repeat=3):
        d=library(u);v=holes(d)
        need(v[-1]==10 and min(v[:-1])>=14)
    return dict(relabel=n,corners=m,latin=k,one_pair=tot//10,all_pairs=tot,
                types=ans,distinct_histograms=len(signatures))


def fees():
    import sys
    sys.path.insert(0,str(E.parent.parent))
    from library import TABLE,PRICE
    v=[PRICE[x]*1000/126 for x in TABLE]
    need(v==[64,65,91,103])
    return [int(x)for x in v]
def cost_run(exe):
    import subprocess
    data=' '.join(map(str,fees()))+'\n9\n'+''.join(text(library(x)).decode('ascii')for x,r in forms3())
    a=subprocess.run([str(exe)],input=data.encode('ascii'),capture_output=True,timeout=200)
    need(a.returncode==0 and not a.stderr,a.stderr[:200])
    return a.stdout.replace(b'\r\n',b'\n')
def witness(deck,k):
    perms=[P[k//24**j%24]for j in reversed(range(5))]
    return {''.join(str(u[int(c)])for u,c in zip(perms,w))for w in deck}
def bills():
    v=fees();rows=defaultdict(list);allf=forms3()
    used=set();prev={}
    for l in (E/'cost85.txt').read_text('ascii').splitlines():
        index,bill,peak,count,w=map(int,l.split())
        need(0<=index<9 and 0<count<=24**5 and 0<=w<24**5)
        t,m=allf[index]
        d=witness(library(t),w)
        prices=[sum(v[int(c)]for c in x)for x in d]
        need(len(prices)==85 and sum(prices)==bill and max(prices)==peak)
        need(index not in prev or prev[index][0]<bill and prev[index][1]>peak)
        prev[index]=bill,peak
        # Exact number of distinct labelled libraries, allowing all axes.
        a,r=divmod(count*m*16*768*12*2*10,24**5)
        need(not r)
        used.add(index)
        rows[bill,peak].append([index+1,a,w])
    need(len(used)==9)
    f=[];val=1000
    for (b,p),outs in sorted(rows.items()):
        if p<val:
            val=p
            i,_,k=outs[0]
            z=witness(library(allf[i-1][0]),k)
            need(sales(z)[0][1]==1860)
            f.append(dict(bill=b*126,peak=p*126,number=sum(q[1]for q in outs),types=outs,deck=sorted(z)))
    return f
def audit():
    return dict(expansion=expansion(),margins=check_cert(),orbits=equality(),cost=bills())

if __name__=='__main__':
    r=audit()
    for t in r['orbits']['types']:print(*t[:3],t[4][2],t[-1])
    print(r['margins'])
    for v in r['cost']:print(v['bill'],v['peak'],v['number'])
