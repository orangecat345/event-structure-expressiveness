"""Sparse projection audit for 12 occupied cells. --quick rechecks all
positive examples and the 84-card strip obstruction. Normal mode rebuilds
the integer grids, strip elimination, last cell, prices and Lean arithmetic.
"""
import os,hashlib,json,argparse,time
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
import shapes,steps,twelve as t
from shapes import H,P,E,need,scores,survey,tempfile
from survey import encode
import upper
spec=spec_from_file_location('previous',P/'verify.py')
previous=module_from_spec(spec)
spec.loader.exec_module(previous)
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    f=[p for p in H.iterdir()if p.suffix in ('.py','.cpp','.lean')]
    f+=[p for p in E.iterdir()if p!=LOCK and p.is_file()]
    f+=[P/'verify.py',P/'upper.py',P/'survey.py',P/'scores.py',P/'evidence'/'minimal38.txt',
        P/'evidence'/'checks.json',P/'evidence'/'margins.txt',P/'evidence'/'cost85.txt',
        H.parent/'evidence'/'representatives.txt',H.parent/'plans.py',H.parent/'layers.py']
    need(previous.sources()==json.loads((P/'evidence'/'checks.json').read_bytes())['sources'])
    return {Path(os.path.relpath(p,H)).as_posix():sha(p)for p in f}
def patterns():
    from itertools import combinations
    upper.check_cert()
    candidates=[int(s.split()[0])for s in (P/'evidence'/'margins.txt').read_text().splitlines()
                if int(s.split()[0]).bit_count()==12 and int(s.split()[1])<=85]
    need(len(candidates)==1 and 38783 in set(upper.orbit(candidates[0])))
    need(upper.show(38783)=='++++/+++./+++./+..+')
    stats=[]
    lines=(E/'matrices.txt').read_bytes().splitlines()
    saved=[]
    for line in lines:
        a=line.split()
        if a[0]==b'S':
            n,v,g,w,amount=map(int,a[1:])
            need(v>=g==w>=amount==len(saved)==len(set(saved)))
            stats.append([n,v,g,w,amount]);saved=[]
            continue
        need(a[0]==b'G')
        n=int(a[1]);r=tuple(map(int,a[2:]))
        need(sum(r)==n and min(r)>=0 and sum(1<<i for i,x in enumerate(r)if x)==38783)
        for v,d in upper.rules():
            if d>1:need(sum(r[j]for j in upper.bits(v))>=d)
        saved.append(r)
    need(not saved and [z[:1]+z[-1:]for z in stats]==[[83,0],[84,10],[85,151]])
    return stats
def easy84():
    # Use only the 15-card list and a fixed 35-card strip. This avoids
    # the general 16-card and 36-card tables after the sizes are known.
    small=t.sets3();R=t.Y
    need(len(small)==6912 and all(t.cover(m)for m in small))
    need({w^t.S for w in small if w&t.S==t.S and t.cover((w^t.S)|R)}=={t.N})
    proof=[]
    for row in steps.cases(84):
        e,h,k,f,g,i,j,l=row
        need(f in (9,10)and (g,i,j,l)==(6,6,9,10))
        X,F=(t.Z,t.N)if f==9 else(t.N,t.Z)
        need(e+k==X.bit_count())
        if e+h==16:
            need((e,h,k)==(8,8,2)and X==t.Z)
            # G=S forces J=N. The second 35-layer then has H+K=Z.
            proof.append([row,0,0,0]);continue
        need(e+h==15)
        choices={w^t.N for w in small if w&t.N==t.N and t.cover((w^t.N)|R)}
        if f==10:
            # I+F has size 16 and hits every order. Enumerate I
            # from I+J=15 and J=N (forced above).
            need(t.N.bit_count()==9)
        choices={z for z in choices if t.cover(z|F)}
        need(len(choices)==9)
        a=b=0
        for u,q in t.split(X,e):
            for m in small:
                if u&m!=u:continue
                a+=1
                y=m^u
                if not t.cover(y|q|R):continue
                b+=1
                need(not any(t.cover(y|q|z)for z in choices))
        proof.append([row,len(choices),a,b])
    return proof
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true')
    g.add_argument('--write',action='store_true')
    flag=parser.parse_args()
    need(__debug__)
    if not flag.write:need(json.loads(LOCK.read_bytes())['sources']==sources())
    start=time.monotonic()
    out={}
    def put(k,v):
        out[k]=json.loads(encode(v))
        print('PASS',k,round(time.monotonic()-start,1),flush=True)
    survey.H=H
    with tempfile.TemporaryDirectory()as tmp:
        if not flag.quick:
            need(shapes.run(85)==(E/'matrices.txt').read_bytes())
            d=steps.process(survey.compile_cpp('strips',tmp),steps.allcases())
            if flag.write:(E/'strips.txt').write_bytes(d)
            need(d==(E/'strips.txt').read_bytes())
            print('PASS splice search',flush=True)
            need(t.fills(survey.compile_cpp('fill',tmp))==(E/'last.txt').read_bytes())
            need(t.generate(survey.compile_cpp('price',tmp),t.bill_decks())==(E/'price.txt').read_bytes())
            put('formal',previous.formal('Cells.lean',6,H))
    put('tables',patterns())
    put('strips',steps.check())
    put('direct84',easy84())
    r=t.audit()
    need(encode(r)==(E/'types.json').read_bytes())
    need(len({v['flows'][1]for v in r['types']})==12 and
         all(v['hist'][1]==1847 for v in r['types'])and r['named']==8599633920)
    put('lifts',[r['alignments'],r['last'],r['translated'],r['named']])
    put('bills',[[w['total'],w['peak'],w['count']]for w in r['prices']])
    put('sources',sources())
    if flag.write:LOCK.write_bytes(encode(out))
    ref=json.loads(LOCK.read_bytes())
    for k,v in out.items():need(v==ref[k],k)
    if not flag.quick:need(encode(out)==LOCK.read_bytes())
    print('PASS',sha(LOCK))
if __name__=='__main__':main()
