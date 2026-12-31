"""What changes in the fixed and adaptive budgets when the bench is known?
Different dossiers: an old mixed input set, and a larger set including match1.
"""
import json,sys,lzma
from fractions import Fraction as F
import context as C
import cover as H, bankcheck as B
from readout import E,T,R,need
FILE=E/'labeled.json.xz'
def rows():
    table=H.load()
    for k,x in table.items():
        tag=int(k[0]in ('skew1','fifo'))
        table[k]=x._replace(context=(*x.context,tag))
    for x in C.newrows():
        c=x.corner;j=(x.row-1)//4-750;place=H.C[c]
        a=(x.row-1)%2;b=((x.row-1)//2)%2
        w=T.REF[place]
        ctx=(place,(j>0)-(j<0),a,b,0)
        table['match1',c,x.row]=T.Record('pin',place,x.row,7,j,w,w,a,b,0,ctx,max(0,abs(j)-w),w,x.answer)
    need(len(table)==169256)
    return table
def run(write=False):
    raw=rows()
    d={s:H.compute(raw,s=='binary',prefer_width=True)for s in ('fine','binary')}
    b=R.pack(d)
    if write:FILE.write_bytes(lzma.compress(b))
    need(lzma.decompress(FILE.read_bytes())==b)
    return d
def verify():
    raw=rows()
    d=json.loads(lzma.decompress(FILE.read_bytes()))
    ref=B.compact(raw);stats={}
    for task,q in d.items():
        binary=task=='binary'
        # At c0, I first, 01, p = 500, labels 1 ? 2 ? 1.
        # Each question at fixed data can only create one new interval.
        sample=[raw['gap1',0,7+24*g]for g in (0,98,118,231,296)]
        need(all(x.pulse==500 and x.context==sample[0].context for x in sample))
        seq=''.join(B.answer(x,task)for x in sample)
        need(seq==('1!!!1'if binary else'1?2?1'),seq)
        limit=2 if binary else 3
        for kind,s in q['curves'].items():
            t=F(0);out=[]
            for cert in s:
                need(F(cert['start'])==t and t<F(cert['stop']))
                t=F(cert['stop'])
                B.price_lower(cert,raw,task,kind)
                x=B.decode(cert,ref,task)
                depth=B.upper(x,limit)
                need(depth==limit)
                out.append([cert['start'],cert['price']])
            need(t==F(1,2))
            stats[task+'_'+kind]=out
            print(task,kind,len(out),out[0],out[-1],'depth',limit,flush=True)
    return stats
if __name__=='__main__':
    if '--write'in sys.argv:
        d=run(True)
        print([(t,k,v[0]['price'],v[-1]['price'])for t,p in d.items()for k,v in p['curves'].items()],flush=True)
    verify()

def contrast():
    """Two fixed minimum banks. The branch depth of a particular optimum
    is NOT invariant; check the unrestricted lower bound and this bank."""
    raw=rows();data=B.compact(raw);d=json.loads(lzma.decompress(FILE.read_bytes()))
    found={}
    key=(H.C[0],-1,1,0,0)
    for task,depth in [('binary',2),('fine',3)]:
        ps=H.candidates(raw,task=='binary')
        old,=H.plan(raw,ps,'absolute')
        chosen,=d[task]['curves']['absolute']
        need(old['price']==chosen['price'])
        B.price_lower(old,raw,task,'absolute')
        x=B.decode(old,data,task)
        maximum=B.upper(x,depth+1)
        need(maximum==depth+1)
        need(not B.enough(x[key],depth))
        picked=B.decode(chosen,data,task)
        need(B.enough(picked[key],depth))
        found[task]=dict(first=old['bank'],second=chosen['bank'],context=key,price=old['price'],
                         depth_first=maximum,depth_second=B.upper(picked,depth),
                         codes=sorted(x[key].items()))
    return found
