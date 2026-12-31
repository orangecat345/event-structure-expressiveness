"""Replay a certified timing monitor. Uses only the Python standard library.
The monitor can name a class only on a promised family of error boxes.
Its membership check and its test tree are separate operations.
"""
import argparse,json,lzma,sys
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import defaultdict
from bisect import bisect_left,bisect_right
import transfer as T
from meter import need
AXES=('gap','pulse','late')
C=list(T.REF)
KINDS=('absolute','scaled','mixed')
LIMIT=F(5,2)
def tables():
    return json.loads(lzma.decompress((T.fifo.EVIDENCE/'precision.json.xz').read_bytes()))
def pick(tab,eps):
    if eps<0:raise ValueError('epsilon must be nonnegative')
    if eps>=LIMIT:return None
    return next(q for q in tab if F(q['start'])<=eps<F(q['stop']))
def values(r):return r.gap,r.pulse,r.late
def label(y,binary):
    return '!'if binary and y!='1'else y
def codeset(rows):
    groups=defaultdict(dict)
    for r in rows:
        prv=groups[r.context].setdefault(values(r),r.answer)
        need(prv==r.answer)
    return groups
def treemap(rec,depth):
    """Search for a small tree on the table of allowed rank triples.
    A node [k,i,L,R] compares z[k] with threshold i (zero based).
    True goes right. Leaves are class names. Empty branches are forbidden.
    """
    best={}
    def height(t):
        if isinstance(t,str):return 0
        return 1+max(height(t[2]),height(t[3]))
    def solve(items,remaining):
        ys={y for x,y in items}
        if len(ys)==1:return next(iter(ys))
        if not remaining or len(ys)>1<<remaining:return None
        key=(items,remaining)
        if key in best:return best[key]
        candidates=[]
        for k in range(3):
            for j in sorted({x[k]for x,y in items})[1:]:
                a=tuple(t for t in items if t[0][k]<j)
                b=tuple(t for t in items if t[0][k]>=j)
                candidates.append((abs(len(a)-len(b)),k,j-1,a,b))
        for s,k,i,a,b in sorted(candidates):
            l=solve(a,remaining-1)
            if l is None:continue
            r=solve(b,remaining-1)
            if r is not None:
                best[key]=[k,i,l,r]
                return best[key]
        best[key]=None
    for h in range(depth+1):
        tree=solve(tuple(sorted(rec.items())),h)
        if tree is not None:
            need(height(tree)==h)
            return tree
    raise ValueError('no decision tree at expected depth')
def thresholds(cert,c):
    a=cert['bank']
    return [[F(x)*(T.REF[c]if a[k]['scaled']else 1)for x in a[k]['tests']]for k in AXES]
def rank_walk(tree,code):
    n=0
    while isinstance(tree,list):
        k,j,l,r=tree
        tree=r if code[k]>j else l
        n+=1
    return tree,n
def compile_trees(cert,groups,binary):
    end=F(cert['stop'])
    t={c:thresholds(cert,c)for c in C}
    @lru_cache(None)
    def ranks(c,k,v):
        a=t[c][k]
        lo=bisect_right(a,F(v)-end)
        hi=bisect_left(a,F(v)+end)
        need(lo<=hi)
        return range(lo,hi+1)
    worst=0;count=0;result={}
    for ctx,cells in sorted(groups.items()):
        table={}
        for coords,y in cells.items():
            y=label(y,binary)
            for r in product(*(ranks(ctx[0],j,x)for j,x in enumerate(coords))):
                need(table.setdefault(r,y)==y)
        tree=treemap(table,2 if binary else 3)
        for code,y in table.items():
            out,n=rank_walk(tree,code)
            need(out==y)
            worst=max(worst,n)
        count+=len(table)
        result[ctx]=tree
    ranks.cache_clear()
    need(worst==(2 if binary else 3))
    return result,count,worst
def decide(cert,tree,ctx,coords):
    ts=thresholds(cert,ctx[0])
    path=[]
    while isinstance(tree,list):
        k,j,left,right=tree
        margin=coords[k]-ts[k][j]
        answer=margin>=0
        path.append(dict(axis=AXES[k],index=j,threshold_ps=str(ts[k][j]),
                    value_ps=str(coords[k]),ge=answer))
        tree=right if answer else left
    return tree,path
def membership(rows,ctx,coords,eps):
    # This domain check is NOT charged as part of the promised test budget.
    return [r for r in rows if r.context==ctx and
              all(abs(x-y)<=eps for x,y in zip(values(r),coords))]
def replay(rows,ctx,coords,eps,kind,binary):
    d=tables()['binary' if binary else 'fine']
    p=pick(d[kind],eps)
    a=membership(rows,ctx,coords,eps)
    obj=dict(context=ctx,readings_ps=list(map(str,coords)),epsilon_ps=str(eps),
             cost_model=kind,task='binary' if binary else 'fine',
             supported_by=len(a),examples=[T.tag(r)for r in a[:4]])
    if p is None:
        obj.update(status='globally_impossible',collision=d['impossible'])
        return obj
    obj.update(period=[p['start'],p['stop']],reference_ps=T.REF[ctx[0]],bank=p['bank'],
               price=sum(p['prices']),dual_pairs=p['dual'])
    if not a:
        obj.update(status='outside_promised_domain')
        return obj
    t,n,w=compile_trees(p,codeset(rows),binary)
    y,path=decide(p,t[ctx],ctx,coords)
    need({label(x.answer,binary)for x in a}=={y}and len(path)<=w)
    obj.update(status='supported',classification=y,steps=path,worst=w)
    return obj
def selftest(stats=None):
    rows=T.load()
    g=codeset(rows)
    need(len(rows)==32296 and sum(map(len,g.values()))==26016)
    summary={}
    for goal,kinds in tables().items():
        for kind in KINDS:
            out=[]
            for p in kinds[kind]:
                trees,n,w=compile_trees(p,g,goal=='binary')
                need(pick(kinds[kind],F(p['start']))==p)
                out.append((p['start'],sum(p['prices']),n))
            key=goal+'_'+kind
            if stats is not None:need(out==stats[key])
            summary[key]=out
    for j,expect in ((703,'1'),(707,'?'),(723,'2'),(739,'1'),(5802,'M'),(6293,'D')):
        a=next(x for x in rows if x.corner==C[0]and x.bench==('pin'if j>1500 else'fifo')and x.row==j)
        for mode in ('scaled','mixed'):
            eps=F(49,20)
            xyz=tuple(v+(eps if i%2==0 else -eps)for i,v in enumerate(values(a)))
            r=replay(rows,a.context,xyz,eps,mode,False)
            need(r['classification']==expect)
    need(replay(rows,(C[0],1,0,1),(210,292,0),0,'absolute',False)['status']=='outside_promised_domain')
    for binary,p in [(True,132),(False,77)]:
        eps=LIMIT
        example=(0,p+F(1,2),0)
        ctx=(C[0],0,1,0)
        need(len({label(x.answer,binary)for x in membership(rows,ctx,example,eps)})==2)
        need(replay(rows,ctx,example,eps,'mixed',binary)['status']=='globally_impossible')
    return summary
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--kind',default='mixed',choices=KINDS)
    p.add_argument('--binary',action='store_true')
    p.add_argument('--error',type=F,default=F(0))
    p.add_argument('--offset',nargs=3,type=F,metavar=('DG','DP','DD'))
    a=p.add_mutually_exclusive_group(required=True)
    a.add_argument('--sample',nargs=3,metavar=('fifo|pin','CORNER','ROW'))
    a.add_argument('--measure',nargs=7,metavar=('CORNER','SIGN','X','Y','G','P','D'))
    a.add_argument('--compile',action='store_true')
    a.add_argument('--test',action='store_true')
    opt=p.parse_args()
    if opt.error<0:p.error('error must be nonnegative')
    if opt.offset and not opt.sample:p.error('--offset requires --sample')
    if opt.test:print(selftest());return
    data=T.load()
    try:
        if opt.compile:
            if opt.error>=LIMIT:p.error('no solution for epsilon >= 5/2')
            f=tables()['binary'if opt.binary else'fine']
            q=pick(f[opt.kind],opt.error)
            trees,n,w=compile_trees(q,codeset(data),opt.binary)
            output=dict(certificate=q,trees=sorted(trees.items()),rank_cells=n,worst=w,
                        axes=AXES,reference_ps=T.REF,kind=opt.kind,binary=opt.binary)
        else:
            ck=(opt.sample or opt.measure)[1 if opt.sample else 0]
            if ck in C:corner=ck
            else:
                if ck not in ('0','1','2','3'):p.error('corner is 0..3 or a corner name')
                corner=C[int(ck)]
            if opt.sample:
                name,_,j=opt.sample
                src=next(r for r in data if (r.bench,r.corner,r.row)==(name,corner,int(j)))
                delta=opt.offset or [F(0)]*3
                if max(map(abs,delta))>opt.error:p.error('offset exceeds error')
                ctx=src.context
                xyz=tuple(x+d for x,d in zip(values(src),delta))
            else:
                ctx=(corner,*map(int,opt.measure[1:4]))
                if ctx[1]not in(-1,0,1)or not set(ctx[2:])<={0,1}:p.error('invalid sign or data')
                xyz=tuple(map(F,opt.measure[4:]))
            output=replay(data,ctx,xyz,opt.error,opt.kind,opt.binary)
            if opt.sample:output['sample']=T.tag(src)
    except (ValueError,ZeroDivisionError,StopIteration)as exc:
        p.error(f'invalid sample or number {exc}')
    print(json.dumps(output,ensure_ascii=False,indent=1))
if __name__=='__main__':main()
