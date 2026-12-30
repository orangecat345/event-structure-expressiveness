"""Replay with Python 3.10+ and a clean Lean 4 build. No solver downloads."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shutil,subprocess,sys

BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[2]
def digest(x):return hashlib.sha256(x if isinstance(x,bytes)else x.read_bytes()).hexdigest()
def encode(x):
    return (json.dumps(json.loads(json.dumps(x)),sort_keys=True,indent=2,
                       ensure_ascii=False)+'\n').encode('utf8')

def modules():
    order={}
    def visit(src):
        name=src.stem
        if name in order:
            need(order[name]==src,'module name clash')
            return
        for t in re.findall(r'^import ([A-Za-z0-9_]+)',src.read_text(encoding='utf-8-sig'),re.M):
            if t=='Std':continue
            c=[base/(t+'.lean') for base in (BASE,) if (base/(t+'.lean')).exists()]
            need(len(c)==1,'missing or ambiguous module '+t)
            visit(c[0])
        order[name]=src
    for p in sorted(BASE.glob('*.lean')):visit(p)
    return order

def lean(order):
    fb=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    exe=os.getenv('LEAN') or (str(fb) if fb.exists() else shutil.which('lean'))
    need(exe,'set LEAN to the path of the Lean 4 executable')
    version=subprocess.check_output([exe,'--version']).decode().split(',')[0].rstrip(')')+')'
    ax={}
    with TemporaryDirectory() as tmp:
        for name,src in order.items():
            file=name+'.lean'
            shutil.copyfile(src,Path(tmp)/file)
            r=subprocess.run([exe,'-o',name+'.olean',file],cwd=tmp,capture_output=True,
                             timeout=240,env={**os.environ,'LEAN_PATH':tmp})
            s=(r.stdout+r.stderr).decode('utf8',errors='replace')
            need(not r.returncode and not re.search('sorry|warning|error',s,re.I),file+' '+s[:1200])
            axioms={t:[z.strip() for z in a.split(',')] for t,a in re.findall(
                r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)}
            axioms.update({t:[] for t in re.findall(r"'([^']+)' does not depend on any axioms",s)})
            expected=re.findall(r'^#print axioms (\S+)',src.read_text(encoding='utf8'),re.M)
            need(axioms and set(axioms)==set(expected) and all(set(a)<={'propext','Classical.choice','Quot.sound'}
                 for a in axioms.values()),file+' '+s[:1600])
            ax[name]=axioms
    print('LEAN',version,len(order),sum(map(len,ax.values())),flush=True)
    return dict(version=version,axioms=ax)



def command(*args):
    return json.loads(subprocess.check_output([sys.executable,'-B',*args],cwd=BASE,
                       timeout=180,env={**os.environ,'PYTHONUTF8':'1'}))

def record():
    paths=set(BASE.glob('*.py'))|set(BASE.glob('*.lean'))|set(extra())
    return {p.relative_to(ROOT).as_posix():digest(p)for p in paths}

def main():
    cli=ArgumentParser(description=__doc__)
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument('--quick',action='store_true',help='only recheck inputs, smoke tests and stored results')
    mode.add_argument('--write',action='store_true',help='store a fresh full replay')
    a=cli.parse_args()
    files=record()
    leaf=BASE/'verified.json'
    old=None if a.write else json.loads(leaf.read_bytes())
    if old:need(files==old['inputs'],'changed sources, re-audit before replacing evidence')
    checks=smoke()
    if a.quick:
        proof=old['lean'];extended=old['extended']
    else:
        proof=lean(modules())
        extended=full()
    result=dict(inputs=files,lean=proof,smoke=checks,extended=extended,
                extended_sha256=digest(encode(extended)))
    need(files==record(),'inputs changed')
    for mod in list(sys.modules.values()):
        p=getattr(mod,'__file__',None)
        if p and Path(p).is_absolute() and ROOT in Path(p).parents and str(p).endswith('.py'):
            need(Path(p).relative_to(ROOT).as_posix() in files,'missing input '+p)
    b=encode(result)
    if a.write:leaf.write_bytes(b)
    need(leaf.read_bytes()==b,'certificate changed')
    print('PASS','QUICK' if a.quick else 'FULL',len(files),'files',digest(b))


from itertools import product,combinations
from math import gcd
from collections import Counter
import threshold as T
from threshold import prices,need,box
import alphabet as A,gap as G
from returns import star,unions,exchange

def extra():
    return {BASE.parent/n for n in ('basis.py','returns.py')}

def allcyclic(B,C,D,n):
    # no equal weights assumed, only rename identities within one type
    blocks=[3]+[5]*B+[6]*C+[7]*D
    units=[x for x in range(1,n) if gcd(n,x)==1]
    caps=Counter()
    answer=[]
    def rec(i,path,code,us):
        caps[i]+=1
        if i==len(blocks):
            answer.append((path,len(code)))
            return True
        h=blocks[i]
        start=path[-1] if i>0 and h==blocks[i-1] else 1
        for x in range(start,n):
            if any((u*x)%n<x for u in us):continue
            if any(code.get((j+x)%n,m|h)!=m|h for j,m in code.items()):continue
            out=dict(code)
            out.update({(j+x)%n:m|h for j,m in code.items()})
            if rec(i+1,path+(x,),out,[u for u in us if u*x%n==x]):return True
        return False
    rec(0,(),{0:0},units)
    return n,dict(caps),answer

def smoke():
    z=command('threshold.py','1','3','3','4','--detail')
    u=command('alphabet.py','1','1','1','2','--order','16')
    v=command('threshold.py','2','2','2','1')
    need(z['history']==64 and len(z['machine']['table'])==64,'carry CLI')
    need(not v['additive_attains']and v['erased']==34,'one full CLI')
    need(u['least_group']['factors']==[2,8]and u['least_cyclic']['modulus']==18,'cyclic CLI')
    for r in ((0,1,1,1),(1,1,1),(-1,3,4,8)):
        try:T.prices(r)
        except ValueError:continue
        raise ValueError('bad multiplicities accepted')
    return dict(sixteen=u,index=G.certificate((2,2,2,2)),rate=T.solve((2,5,3,4)),one_full=v)

def named(R):
    """No assumed choice of equal weights. Independently check implemented
    upper tables on every named cut and successor, not just counter labels.
    """
    w=T.machine(R)
    labels=[i for i,m in enumerate(R)for k in range(m)]
    u=unions([T.TRI[i] for i in labels])
    S={len(u)-1:w['start']}
    edges=0
    for m in range(len(u)-1,-1,-1):
        row=w['table'][S[m]]
        need(row['blocked']==u[m],'mask mismatch')
        for i,t in enumerate(labels):
            b=1<<i
            if b&m:
                l=row['next'][t]
                need(l is not None and S.setdefault(m^b,l)==l,'identity order')
                edges+=1
    need(len(S)==len(u) and len(set(S.values()))==w['states'],'inaccessible')
    return len(u),edges

def anchors(R):
    A=box(R[:3])
    n=prices(R)['packing'];c=0
    for i in range(R[3]+1):
        H=[(k,x)for k in range(R[3]+1)for x in A if k==i or
           (k<i and not T.cover(x))or(k>i and not T.cover(tuple(a-b for a,b in zip(R,x))))]
        need(len(H)==n and all(j==l or not G.edge(x,y)
             for (j,x),(l,y) in combinations(H,2)),'saturation rigidity')
        c+=1
    return c

def full():
    res={}
    print('CHECK finite, arbitrary and additive witnesses',flush=True)
    stat=Counter()
    for R in product(range(1,5),repeat=4):
        h=prices(R)
        t=star(T.TRI[:3],R[:3],R[3])
        need(t['lower']==h['packing']and t['positive']==h['positive'],'old formulas')
        if min(R)==1:
            w=T.machine(R)
            stat['machines']+=1
            stat['vectors']+=len(box(R))
            if sum(R)<=11:
                z,e=named(R)
                stat['named_examples']+=1;stat['cuts']+=z;stat['moves']+=e
        if max(R)<=3:stat['anchors']+=anchors(R)
        if min(R[:3])==1:
            T.subgroup(R)
            stat['groups']+=1
            for u,v in ((0,0),(1,0),(0,1),(3,6)):
                stat['finite_cuts']+=A.verify_table(R,u,v)
                stat['finite_presentations']+=1
    for n in (12,16,25,27,49,101):
        z=T.solve((1,n-1,n-1,n))
        need(z['required_torsion']==n and z['history']==4*n*n,'prescribed torsion')
    res['tests']=dict(stat)
    print('CHECK general integer lower bound',flush=True)
    res['rotations']=G.rotations()
    res['gaps']=[G.certificate(R)for R in
        [p+(d,) for p in product(range(2,6),repeat=3) for d in (2,7)]+[(2,3,12,31),(5,5,5,1000)]]
    print('CHECK cyclic representations',flush=True)
    cases=cnt=sol=matches=0
    for b,c,d in product(range(1,5),range(1,5),range(1,4)):
        R=(1,b,c,d)
        p,q,j,L,_=A.data(R)
        for n in range(L-1,L+min(p,q)+5):
            zs=A.alternatives(R,n)
            vs=[(u,(n-L-u*q)//p) for u in range(p) if n-L>=u*q and (n-L-u*q)%p==0]
            need(vs==[t['padding']for t in zs],'missing lattice')
            for t in zs:
                A.verify_table(R,*t['padding'])
                matches+=1
            z,y=A.exhaust_cyclic(R,n)
            cases+=1;cnt+=z;sol+=y
    res['cyclic']=dict(orders=cases,normalized_presentations=matches,
                       generating_pairs_tested=cnt,generating_pairs_valid=sol)
    # Stronger finite exclusion here does not presume the optimal relations.
    z=[allcyclic(1,1,2,n)for n in (16,17,18)]
    need(not z[0][2]and not z[1][2]and z[2][2],'unrestricted alphabet')
    res['unrestricted']=z
    res['examples']=[A.optimum(r) for r in ((1,1,1,1),(1,1,1,2),(1,2,2,2),(1,3,3,4),
                                         (1,3,5,2),(1,4,6,1),(1,15,15,16))]
    return res
if __name__=='__main__':main()
