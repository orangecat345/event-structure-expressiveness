"""The unique 85-card margin pattern with support twelve and its lifts."""
from holes import *
from collections import defaultdict
from itertools import combinations_with_replacement as multisets
import upper
from fractions import Fraction
from survey import encode
D=1<<63
R=Z^D
points={r:[v for v in product(range(3),repeat=3)if sum(v)%3==r]for r in range(3)}
def short(x):
    return L.indices(63-(3-k)*4**i for i in range(3)for k in range(3)if k!=x[i])
def deck(x,y,t=(0,0,0)):
    return [[N,short(x),R,D],
            [short(y),Z,N,0],
            [R,N,short(t),0],
            [D,0,0,Y]]
def words(grid):
    return {plans.word(3,k)+str(i)+str(j)for i,q in enumerate(grid)
            for j,p in enumerate(q)for k in L.bits(p)}
def valid(grid):
    for a,b in combinations(range(4),2):
        for c,d in combinations(range(4),2):
            need(cover(grid[a][c]|grid[b][c]|grid[a][d]|grid[b][d]))
def orient():
    # A canonical ten-point corner Y. The catalogue includes every
    # letter relabelling. Sort the other layers by their sizes.
    actual=set()
    for w in plans.designs4():
        u=w>>192
        if u!=Y:continue
        q=tuple(sorted(((w>>(64*i))&((1<<64)-1)for i in range(3)),key=int.bit_count))
        actual.add(q)
    desired={(short(x),N,Z)for x in points[0]}|{(short(x),R,N|D)for x in points[2]}
    need(len(actual)==18 and actual==desired)
    need(len({q[1]for q in actual if q[0]==S})==1)
    need({q[2]for q in actual if q[1]==R}=={N|D})
    return len(actual)
def corners():
    m=sets3()
    need(len(m)==6912 and all(cover(w)for w in m))
    data=[]
    for p,q in split(Z,9):
        v={w^p for w in m if w&p==p and cover((w^p)|q|N) and cover((w^p)|q|Y)}
        need(v==({short(x)for x in points[2]}if q==D else set()))
        data.append([q,len(v)])
    return data
def fills(exe):
    data=''.join(f'{N:x} {Y:x} {short(x)|D:x}\n'for x in points[2])
    a=subprocess.run([str(exe)],input=data.encode('ascii'),capture_output=True,timeout=300)
    need(not a.returncode and not a.stderr,a.stderr[-200:])
    return a.stdout.replace(b'\r\n',b'\n')
def result():
    v=(E/'last.txt').read_text('ascii').splitlines()
    need(len(v)==9)
    for row in v:
        m,r,n,z=row.split()
        need(int(m,16)==Z and r=='R'and int(n)==1 and int(z)>0)
    return sum(int(row.split()[-1])for row in v)
def types():
    remaining=set(multisets(points[2],2))
    groups=[]
    while remaining:
        a=min(remaining)
        orbit={tuple(sorted(tuple(x[i]for i in p)for x in a))for p in permutations(range(3))}
        need(orbit<=remaining)
        remaining-=orbit
        groups.append((a,len(orbit)*(1+(a[0]!=a[1]))*9))
    need(len(groups)==12 and sum(v for t,v in groups)==729)
    return groups
def translated():
    pool=Counter()
    for x,y,t in product(points[2],points[2],points[0]):
        grid=deck(x,y,t)
        valid(grid)
        z=words(grid);holes=upper.holes(z)
        need(len(z)==85 and holes[-1]==12 and min(holes[:-1])>=14)
        q=tuple(tuple((a-b)%3 for a,b in zip(w,t))for w in(x,y))
        key=min(tuple(sorted(tuple(w[i]for i in p)for w in q))for p in permutations(range(3)))
        pool[key]+=1
    need(dict(pool)==dict(types()))
    return len(pool)
def bill_decks():
    return [(upper.library(t),10*16*768*12*2*v)for t,v in upper.forms3()]+[
        (words(deck(*t)),10*576*768*2*v)for t,v in types()]
def generate(exe,bank):
    data=' '.join(map(str,upper.fees()))+'\n'+str(len(bank))+'\n'+''.join(upper.text(d).decode('ascii')for d,n in bank)
    a=subprocess.run([str(exe)],input=data.encode('ascii'),capture_output=True,timeout=240)
    need(not a.returncode and not a.stderr,a.stderr[-180:])
    return a.stdout.replace(b'\r\n',b'\n')
def inspect(text,bank):
    groups=defaultdict(list)
    prev={};values=upper.fees()
    for line in text.splitlines():
        i,b,p,c,k=map(int,line.split())
        need(0<=i<len(bank)and 0<=k<24**5 and 1<=c<=24**5)
        need(i not in prev or (b>prev[i][0]and p<prev[i][1]))
        prev[i]=(b,p)
        d,n=bank[i]
        q=upper.witness(d,k);need(len(q)==85)
        fees=[sum(values[int(s)]for s in w)for w in q]
        need(sum(fees)==b and max(fees)==p)
        m,r=divmod(n*c,24**5)
        need(not r)
        groups[b,p].append([i+1,m,k])
    need(len(prev)==len(bank))
    out=[];limit=10000
    for (b,p),parts in sorted(groups.items()):
        if p>=limit:continue
        limit=p
        i,c,k=parts[0]
        d=upper.witness(bank[i-1][0],k)
        upper.sales(d)
        out.append(dict(total=b*126,peak=p*126,count=sum(row[1]for row in parts),choices=parts,deck=sorted(d)))
    return out
def price():
    a=(E/'price.txt').read_bytes()
    old=(P/'evidence'/'cost85.txt').read_bytes()
    need(a.startswith(old))
    return inspect(a,bill_decks())
def margin():
    rows=[]
    for (v,b),(d,n)in zip(types(),bill_decks()[9:],strict=True):
        freq=[Counter(w[j]for w in d)for j in range(5)]
        hist,lo,hi=upper.sales(d)
        flows=[sum(sum(f[a]for a,f in zip(w,freq))**k for w in d)for k in (2,3,4)]
        rows.append(dict(vectors=[''.join(map(str,x))for x in v],size=b,named=n,hist=hist,
                         min_private=lo,max_private=hi,flows=flows))
    need(sum(x['named']for x in rows)==6449725440)
    return rows
def audit():
    return dict(alignments=orient(),split=corners(),last=result(),translated=translated(),
                types=margin(),prices=price(),named=sum(n for d,n in bill_decks()))
def produce():
    survey.H=H
    with tempfile.TemporaryDirectory()as tmp:
        (E/'last.txt').write_bytes(fills(survey.compile_cpp('fill',tmp)))
        (E/'price.txt').write_bytes(generate(survey.compile_cpp('price',tmp),bill_decks()))
    result=audit()
    (E/'types.json').write_bytes(encode(result))
    for x in result['types']:print(x['vectors'],x['size'],x['hist'].get(1),x['hist'].get(2),x['flows'][:2])
    print(result['named'])
    for z in result['prices']:print(z['total'],z['peak'],z['count'],[x[0]for x in z['choices']])
if __name__=='__main__':produce()
