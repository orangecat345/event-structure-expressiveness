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


from copy import deepcopy
from itertools import product,combinations
import column,lift,live,clocks
from column import need
sys.path.insert(0,str(BASE.parent/'循环接口'))
import cyclic

def extra():
    F=['basis.py','returns.py','order.py','transport.py','multiplier.py',
        '循环接口/cyclic.py','重数分界/threshold.py','verified.json','循环接口/verified.json']
    return [BASE.parent/t for t in F]+[BASE/t for t in
        ('column307.txt','bill44.json','sections12.json','two.json')]

def rejects(f,*args):
    try:f(*args)
    except ValueError as err:return str(err)
    raise AssertionError('accepted a corrupted input')

def corrupted():
    bad={}
    c=json.loads((BASE/'bill44.json').read_bytes())
    t=deepcopy(c);t['events'][0]['scale']+=100000
    bad['coefficient']=rejects(lift.proof,t)
    t=deepcopy(c);t['events']=[]
    bad['local']=rejects(lift.proof,t)
    t=deepcopy(c);t['shifts'][0][-1]=-1
    bad['sign']=rejects(lift.proof,t)
    s=json.loads((BASE/'sections12.json').read_bytes())
    s[0][0]=s[0][1]
    bad['section']=rejects(lift.sections,s)
    F=live.sources()
    x=(0,0,0,0);F[1][x]=F[0][x]
    bad['injection']=rejects(live.strip,F)
    D,A=live.machine(7)
    A[0][0,0,0]=1,0,0
    bad['external']=rejects(live.run,7,True,None,(D,A))
    b=column.parse((BASE/'column307.txt').read_text(encoding='ascii'))
    bad['exclusion']=rejects(column.legal,b[-2]*2)
    bad['price']=rejects(column.upper,b[-3],20)
    return bad

def compare():
    T=live.physical(True)
    ref=cyclic.cut_table(cyclic.FULL)[1]
    need(set(T)==set(ref),'different cuts')
    for c,(u,f,t)in ref.items():
        need(T[c]==((u,int(f)),t),'different named command')
    need(column.V==live.V,'coordinate order')
    return dict(cuts=len(T),steps=sum(len(w[1])for w in T.values()))

def smoke():
    c=column.checks()
    d=lift.proof()
    u=lift.sections()
    e=live.example(10)
    need(e['cycle']['bits']==[11,12] and e['cycle']['joint']==2040,'integer threshold')
    return dict(first=c,price=d,sections=u,protocol=compare(),example=e,clock=clocks.cover(10))

def supports():
    # Local relation independent of generator order. Check the combinatorial
    # description by direct same-output tests after every common deletion.
    from itertools import combinations
    n=0
    for x,y in combinations(live.V,2):
        r=all(live.window(tuple(a-b for a,b in zip(x,g)))==
              live.window(tuple(a-b for a,b in zip(y,g)))
              for g in product(*(range(min(a,b)+1)for a,b in zip(x,y))))
        need(r==((x,y)in column.U),'missing common-suffix edge')
        n+=r
    S={e for e in column.U if len(e)==2}
    triangles={v for v in combinations(live.V,3)if all(t in S for t in combinations(v,2))}
    need(triangles=={e for e in column.U if len(e)==3}and
         all(x[0]!=y[0]for x,y in S),'triangle catalogue')
    return dict(edges=n,triangles=len(triangles))

def full():
    mu=column.parse((BASE/'column307.txt').read_text(encoding='ascii'))[-3]
    return dict(named=column.named(),exclusions=column.upper(mu,21),errors=corrupted(),
         independent_cliques=supports(),
         clocks={p:dict(history=clocks.cover(p),tests=clocks.tests(p))for p in range(7,31)},
         repeated=[clocks.bounds(10,n,n+1)for n in range(1,8)],
         machines=[command('live.py','--modulus',str(p))for p in (7,8,10,23)])

if __name__=='__main__':main()
