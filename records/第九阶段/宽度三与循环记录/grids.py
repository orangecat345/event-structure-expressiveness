"""Generate the *complete* folded upper controllers for widths 1..8.
All files can be regenerated using only Python 3's standard library.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from reference import HERE,demand
from cube import profile_cost,edges,bits
from crossings import neutrals
from corner import FACES,SELECT,PRE,TER,ACTIVE,blocked

def xor_rows(U):
    return [tuple(sorted(u^x for u in U)) for x in range(8)]
PROFILES={
    4:xor_rows((0,3,5,6)),
    5:((3,5,6),(2,4,7),(1,4,7),(3,5,6),(1,2,7),(3,5,6),(3,5,6),(1,2,7)),
    6:((1,7),(3,5),(3,5),(1,7),(5,6),(4,7),(4,7),(5,6)),
    7:((7,),)*8}
EXTRA={4:1196,5:692,6:418,7:96}
# (fork type, physical side, source point sent to this fork)
ROUTES={19:((1,0,0),),20:((1,0,0),),21:((0,0,0),),24:((0,0,0),),
        28:((0,1,0),),29:((1,1,0),),
        31:((0,1,0),(1,0,1)),33:((1,1,0),(0,0,1))}
TYPES=sorted([-1]+list(ROUTES))
FACES_GRID=tuple(product(TYPES,repeat=3))
def weight(g):return 2**sum(i in (20,24)for i in g)*40**g.count(-1)
def plane(i,v):
    return sum(1<<k for k in range(8)if k>>(2-i)&1==v)
def apply(fork,M):
    if -1 in fork:return (255,)
    centers=0
    for a,b,c in product(*(ROUTES[i] for i in fork)):
        u,v,k=[4*x+2*y+z for x,y,z in zip(a,b,c)]
        if v in M[u]:centers|=1<<k
    if not centers:return (255,)
    must=[];others=0
    for i,j in enumerate(fork):
        for k in ((1,)if j in TER else (0,1)):
            row=plane(i,k)
            if row&centers:must.append(row)
            else:others|=row
    if others:must.append(others)
    return tuple(sorted(must))
def encode(data):
    return ''.join(' '.join(map(str,(*g,len(data[g]),*data[g])))+'\n'for g in FACES_GRID)
def mode():
    # 0..80 lexicographic d,a,b,c. With a registration present there
    # remain seven empty cases and exactly six non-empty cases.
    domain=[]
    for x in range(8):
        for digits in product(range(3),repeat=4):
            if not x&blocked(sum(int(c!=0)<<(2*i)for i,c in enumerate(digits))):
                domain.append((x,''.join(map(str,digits))))
    demand(len(domain)==94,'folded domain')
    active={i:(p,q)for i,p,q,_ in SELECT}
    extra={20:0,23:1,24:0,25:1}
    # In each early-registration case the compatible no-registration row
    # is a singleton block. Assign it exactly as indicated below.
    early={36:89,37:90,38:85,39:86,40:82,41:83}
    lines=[]
    for i,h in enumerate(FACES):
        chunk=[]
        for t in h:
            pt=(int(t[1]),'0000')if t.startswith('T')else (0,t)
            b=0
            if i in ACTIVE:b=active[i].index(t)if t in active[i]else extra[i]
            chunk.append((domain.index(pt),b))
        if i in early:chunk.append((early[i],0))
        lines.append(' '.join(map(str,[len(chunk)]+[z for p in sorted(chunk)for z in p])))
    return '\n'.join(lines)+'\n'
def make(w):
    M=PROFILES[w]
    demand(len(M)==8 and all(len(set(v))==8-w and not edges(bits(v))for v in M),'bad profile')
    demand(profile_cost(M)==EXTRA[w] and neutrals(M)==0,'wrong bill')
    d={g:apply(g,M) for g in FACES_GRID}
    cost=sum(weight(g)*len(t)for g,t in d.items())
    demand(cost==125000+EXTRA[w],'wrong upper',w,cost)
    return encode(d)
TRIPLE=(0,140608,134056,130832,126196,125692,125418,125096,125000)
HIGH={28,29,31,33}
DUAL={31,33}
ZERO={19,20,28,31}
def split(dims,g):
    if any(g[i] not in HIGH for i in dims):return (255,)
    origin=255
    for i in dims:origin &= plane(i,0)
    return (255^origin,)+tuple(plane(i,0)for i in dims if g[i]in DUAL)
def pair(dims,g,w):
    if w==3:return split(dims,g)
    if w==2:
        i,j=dims
        if -1 in (g[i],g[j]) or (g[i]in ZERO)==(g[j]in ZERO):return (255,)
        a=[plane(k,0)for k in dims if g[k]not in TER]
        b=[plane(k,1)for k in dims]
        if not {g[i],g[j]} & DUAL:b=[b[0]|b[1]]
        return tuple(a+b)
    raise ValueError(w)
def rectangles(g,w):
    if w==1:ways=[split([i],g)for i in range(3)]
    elif w in (2,3):ways=[split([0],g),pair([1,2],g,w)]
    elif w==8:ways=[(255,)]
    else:return apply(g,PROFILES[w])
    from functools import reduce
    from operator import and_
    return tuple(sorted(reduce(and_,r) for r in product(*ways)))
def table(w):
    demand(1<=w<=8,'width')
    d={g:rectangles(g,w) for g in FACES_GRID}
    demand(sum(weight(g)*len(t)for g,t in d.items())==TRIPLE[w],'triple cost',w)
    t=encode(d)
    if w in PROFILES:demand(t==make(w),'profile')
    return t
def write(folder):
    folder=Path(folder);folder.mkdir(exist_ok=True,parents=True)
    (folder/'mode.txt').write_bytes(mode().encode('ascii'))
    for w in range(1,9):(folder/f'w{w}.txt').write_bytes(table(w).encode('ascii'))

def audit(folder=HERE/'tables'):
    demand((folder/'mode.txt').read_bytes()==mode().encode('ascii'),'mode')
    for w in range(1,9):
        demand((folder/f'w{w}.txt').read_bytes()==table(w).encode('ascii'),'wrong table',w)
    return {w:TRIPLE[w] for w in range(1,9)}
if __name__=='__main__':
    write(HERE/'tables')
    print(audit())
