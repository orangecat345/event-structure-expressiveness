"""Find small upper and lower certificates from the one-ps witnesses.
A predicate has a name (axis, multiplier-type) and one real threshold.
"""
import readout as A
from readout import R,T,P,E,need
from fractions import Fraction as F
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations,product
from bisect import bisect_left,bisect_right
from math import prod
import sys,json,lzma
AXES=('gap','pulse','late')
TYPES={'absolute':('A',),'scaled':('S',),'mixed':('A','S')}
C=R.CORNERS
ONE=F(1,2)
FILE=E/'meters.json.xz'
def load(pin=False):
    rows={}
    for kind in (['pin']if pin else ['pin','fifo']):
        meta,data=A.stored(kind)
        for (j,c,d),rec in data.items():
            if d!='raw':continue
            for p in rec:
                r=T.record(p)
                k=(j,C.index(c),p.row)
                rows[k]=r
    for p in T.load():rows[p.bench,C.index(p.corner),p.row]=p
    need(len(rows)==(121224 if pin else 145240))
    return rows
def answer(r,binary):
    return '!' if binary and r.answer!='1'else r.answer
def candidates(rows,binary):
    # Pick measured neighbours by direction and board. Do not assume these
    # choices suffice. All upper bounds are independently replayed.
    books=defaultdict(dict)
    for k,r in rows.items():
        j,s,i=k
        if r.x or not r.y: # use all four final words for d
            if j!='late1':continue
        if j in ('skew1','gap1'):
            if r.context[1]==0 or(j=='gap1'and r.pulse!=500):continue
            val=r.gap
        elif j=='pulse1':val=r.pulse
        elif j=='late1':
            if r.mode!=6:continue
            val=r.late
        else:continue
        book=books[j,s,r.context]
        a=book.setdefault(val,k)
        need(answer(rows[a],binary)==answer(r,binary))
    pairs=[]
    for (j,c,ctx),tab in sorted(books.items()):
        z=sorted(tab)
        for a,b in zip(z,z[1:]):
            x,y=tab[a],tab[b]
            if answer(rows[x],binary)==answer(rows[y],binary):continue
            need(b==a+1,'not dense',j,c,a,b)
            pairs.append((x,y))
        if j=='gap1':
            u=books.get(('skew1',c,ctx),{})
            a=next((l for l in z if l in u and
                    answer(rows[tab[l]],binary)!=answer(rows[u[l]],binary)),None)
            if a is not None:pairs.append((u[a],tab[a]))
    # Every observed separator must include at least one nonempty interval.
    base={}
    for k,l in pairs:
        x=rows[k];y=rows[l]
        need(x.context==y.context and answer(x,binary)!=answer(y,binary))
        parts=sorted((i,*sorted((getattr(x,n),getattr(y,n))))for i,n in enumerate(AXES)
                if getattr(x,n)!=getattr(y,n))
        need(parts)
        key=(T.REF[x.corner],*parts)
        base.setdefault(key,(k,l))
    return list(base.values())
def demands(rows,pairs,kind):
    d=[]
    for a,b in pairs:
        x,y=rows[a],rows[b]
        z={}
        for k,n in enumerate(AXES):
            l,h=sorted((getattr(x,n),getattr(y,n)))
            if l==h:continue
            for m in TYPES[kind]:
                z[(k,m)]=(l,h,T.REF[x.corner]if m=='S'else 1)
        d.append(z)
    return d
def edges(d):
    t={F(0),ONE}
    for a,b in combinations(d,2):
        for p in a.keys()&b.keys():
            l,r,u=a[p];w,z,v=b[p]
            for e in [F(z*u-l*v,u+v),F(r*v-w*u,u+v)]:
                if 0<e<ONE:t.add(e)
    return sorted(t)
def choices(d,eps):
    # For a finite set of half-open intervals a point may be moved to a
    # right endpoint without losing coverage of the intervals it meets.
    opt={}
    for j,p in enumerate(d):
        for key,(l,r,u)in p.items():
            w=(r-eps)/u
            h=0
            for i,q in enumerate(d):
                if key not in q:continue
                a,b,v=q[key]
                if a+eps<w*v<=b-eps:h|=1<<i
            need(h>>j&1)
            opt.setdefault(h,key)
    sets=sorted(opt,key=lambda n:-n.bit_count())
    keep=[]
    for h in sets:
        if not any(h&s==h for s in keep):keep.append(h)
    return {h:opt[h]for h in keep}
def indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask^=bit
def solve(opt,n):
    group=[[z for z in opt if z>>i&1]for i in range(n)]
    adj=[]
    for h in group:
        a=0
        for g in h:a|=g
        adj.append(a)
    def parts(mask):
        while mask:
            q=mask&-mask;comp=0
            while q:
                comp|=q
                mask&=~q
                p=q;q=0
                for i in indices(p):q|=adj[i]&mask
            yield comp
    @lru_cache(None)
    def pack(mask):
        if not mask:return ()
        m=min(indices(mask),key=lambda i:(adj[i]&mask).bit_count())
        a=(m,)+pack(mask&~adj[m])
        if (adj[m]&mask).bit_count()<=2:return a
        return max(a,pack(mask^(1<<m)),key=len)
    @lru_cache(None)
    def hit(mask):
        if not mask:return ()
        m=min(indices(mask),key=lambda i:len(group[i]))
        best=None
        for z in group[m]:
            a=(z,)+hit(mask&~z)
            if best is None or len(a)<len(best):best=a
            if len(best)==len(pack(mask)):break
        return best
    cover=[];dual=[]
    for comp in parts((1<<n)-1):
        a=hit(comp);b=pack(comp)
        cover.extend(a);dual.extend(b)
    return cover,dual
def plan(rows,pairs,kind,prefer_width=False):
    d=demands(rows,pairs,kind)
    if prefer_width:
        # Resolve interchangeable tests toward the pulse axis. Some minimum
        # banks otherwise need more sequential questions than necessary.
        d=[dict(sorted(v.items(),key=lambda item:item[0][0]!=1))for v in d]
    t=edges(d)
    intervals=[]
    for a,b in zip(t,t[1:]):
        opt=choices(d,a)
        p,q=solve(opt,len(d))
        if not intervals or len(p)!=intervals[-1]['price']:
            intervals.append(dict(start=str(a),price=len(p),dual=[pairs[j]for j in q]))
        proof=intervals[-1]
        proof['stop']=str(b)
        bank=[]
        for s in p:
            key=opt[s]
            pts=[d[i][key]for i in indices(s)]
            l=max((x+b)/u for x,y,u in pts);r=min((y-b)/u for x,y,u in pts)
            need(l<=r)
            bank.append((key[0],key[1],str((l+r)/2)))
        proof['bank']=sorted(bank)
    return intervals
def compute(rows,binary,prefer_width=False):
    ps=candidates(rows,binary)
    curves={kind:plan(rows,ps,kind,prefer_width)for kind in TYPES}
    return dict(candidates=ps,curves=curves)
def run(write=False):
    rows=load()
    d={k:compute(rows,k=='binary')for k in ('fine','binary')}
    b=R.pack(d)
    if write:FILE.write_bytes(lzma.compress(b))
    need(b==lzma.decompress(FILE.read_bytes()))
    return d
if __name__=='__main__':
    if 'pin'in sys.argv:
        rows=load(True)
        v={k:compute(rows,k=='binary')for k in ('fine','binary')}
    else:v=run('--write'in sys.argv)
    for k,d in v.items():
        print(k,len(d['candidates']))
        for c,curve in d['curves'].items():print(c,[(p['start'],p['price'],len(p['dual']))for p in curve])
