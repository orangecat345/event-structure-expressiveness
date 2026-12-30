"""Replay with Python 3.10+ and a clean Lean 4 build. No solver downloads."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shutil,subprocess,sys

BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[3]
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
            c=[base/(t+'.lean') for base in (BASE,BASE.parent) if (base/(t+'.lean')).exists()]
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
from copy import deepcopy
from collections import Counter
import cyclic as C,extract as X,packing as P,transport,erase
from cyclic import FULL,H,need,bits
def extra():
    return ({BASE.parent/n for n in ('basis.py','returns.py','order.py','transport.py','multiplier.py',
            'erase.py','ChartLRAT.lean','local_44.lrat.xz','ReturnCost.lean','重数分界/threshold.py')}|
         {X.WM/(n+'.py') for n in ('common','distances','blind','horizon')}|
         {X.V3/(n+'.py') for n in ('chp_rges_rtl_compiler','finite_ges','chp_ges','signal_process','mc_engine')}|
         {ROOT/'guard_simulator'/(n+'.py')for n in ('__init__','common/__init__','common/values',
                  'ebes/__init__','ebes/model','ebes/semantics','ges/__init__','ges/expressions','ges/model','ges/semantics')}|
         {X.SOURCE})

def reject(f,*a):
    try:f(*a)
    except (ValueError,KeyError):return
    raise ValueError('non-rejecting check')

def smoke():
    z=command('cyclic.py','--detail')
    u=command('cyclic.py','--copies','3')
    v=command('extract.py')
    need(encode(z)==encode(C.compare(detail=True)),'triangle CLI')
    need(encode(u)==encode(C.powers_report(3))and u[-1]['history']['bits']==[17,17]and
         u[-1]['erased']['bits']==[18,18],'three copies')
    t=command('cyclic.py','--reported-B','0x80')
    r=command('cyclic.py','--reported-T','7')
    need(t['history']['price']==t['erased']['price']==75,'full identity')
    need(r['history']['price']==56 and r['erased']['price']==58,'registered bits')
    need(v['fold']['counts']==list(FULL)and v['occurrence']['post_window']==272,'GES CLI')
    for q in (3,4):
        g=deepcopy(z['history']['test']['machine'])
        if q==3:g['table'][g['start']]['out'][1]=1
        else:g['table'][g['start']]['next'][0]=None
        reject(C.validate,FULL,0,0,False,g)
    for h in ([3,1,1,1],[2,2,1,-1]):reject(C.report,h)
    reject(C.report,FULL,256);reject(C.report,FULL,1,8)
    g=json.loads(X.SOURCE.read_bytes())
    for h in ('guards','updates','occurrences','restart'):
        w=deepcopy(g)
        if h=='guards':w[h][next(iter(w[h]))]=False
        elif h=='updates':w[h][next(iter(w[h]))]={'q':1}
        elif h=='occurrences':
            v=w['ebes']['events']
            x=Counter(a['action']for a in v)
            next(a for a in v if x[a['action']]==2)['action']='split'
        else:w['processes'][0]['restart']=True
        reject(X.read,w)
    return dict(examples=z,three=u,one=C.report(S=1),full=t,registered=r,source=v)

def all_interfaces():
    z=Counter();reports=[]
    gh=hashlib.sha256()
    for R in product(range(3),repeat=4):
        ref=X.markings(R)
        _,rels=P.check_relation(R)
        z.update(dict(graphs=1,pairs=rels['pairs'],compatible=rels['compatible']))
        for S in range(1<<sum(R)):
            for J in range(8):
                K=P.verify_pile(R,S,J)
                hist=C.formula(R,S,J)
                rows=[]
                for e in (False,True):
                    f=C.compile_cover(R,S,J,e)
                    row=C.validate(R,S,J,e,f,ref)
                    rows.append(row)
                    need(row['states']>=K,'packing')
                    z.update(dict(tables=1,stored=row['states'],reachable_pairs=row['pairs'],moves=row['moves']))
                z.update(dict(interfaces=1,physical_cuts=len(ref),arcs=rows[0]['edges'],
                              strict=rows[0]['states']<rows[1]['states']))
                gh.update(repr((R,S,J,K,tuple(tuple(t.values())for t in rows))).encode('ascii'))
                if R==FULL and J==0:reports.append([S,K,rows[0]['states'],rows[1]['states']])
        if sum(R)>=7:print('CHECK',R,z['interfaces'],flush=True)
    need(z['interfaces']==19208 and z['strict']==8,'census')
    return dict(counts=dict(z),summary_digest=gh.hexdigest(),all_B_only=reports,
        full_pairs=P.check_relation(FULL)[1],effects=P.landscape())

def full():
    z={}
    print('CHECK generated GES and marked graph',flush=True)
    g=json.loads(X.SOURCE.read_bytes())
    need(g==X.generate(),'frozen source')
    z['source']=X.replay(g,True)
    for seed in (5,22,83,1429):
        q=X.replay(X.generate(seed=seed),False)
        need(q['history']==z['source']['history'] and q['erased']==z['source']['erased'],'role permutation')
    z['rename_seeds']=[5,22,83,1429]
    for J in (0,1,3,7):
        a=C.powers_report(22,J)
        z['powers_%d'%J]=a
        n=7+2*J.bit_count()
        pairs=transport.powers_report(22)
        # Independent lower bound on every product slice with exactly k
        # live copies. Reconstruct coefficients by multiplying polynomials.
        coef=[1]
        for i,w in enumerate(a):
            h=[0]*(len(coef)+1)
            for j,m in enumerate(coef):h[j]+=n*m;h[j+1]+=m
            coef=h
            for t in ('history','erased'):
                want=[h[0]+sum(c*v[t]['states'][j] for c,v in zip(h[1:],pairs))for j in (0,1)]
                need(want==w[t]['states'],'binomial bounds')
    print('CHECK 43 and 45, product multiplier',flush=True)
    z['dual']=C.order.dual()
    z['lrat']=erase.negatives(core=True,verbose=True)
    z['whole']=transport.check()
    print('CHECK all cyclic contracts',flush=True)
    z['cycle']=all_interfaces()
    return z
if __name__=='__main__':main()
