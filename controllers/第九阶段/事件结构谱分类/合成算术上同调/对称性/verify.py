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


import lower,tables,torsion,orbits,online,counts,coupled,multiplier_sym as mul
from basis import need
def extra():
    return set(BASE.glob('*.lrat.xz'))|{BASE/'balanced3.txt',BASE/'balanced6.txt'}|{
        BASE.parent/v for v in ('basis.py','returns.py','order.py','erase.py','ChartLRAT.lean',
        '最优表/starproof.py','最优表/extensions.py','循环接口/cyclic.py','重数分界/threshold.py')}

def fail(f):
    try:f()
    except (ValueError,AssertionError):return True
    raise ValueError('false instance accepted')

def smoke():
    a=tables.audit()
    need([a[n]['split']for n in (43,45,47,50)]==[8,0,24,0],'wrong width')
    H=torsion.audit()
    need(H['subgroups']==420 and H['dimensions']=={0:340,1:80},'census')
    t=orbits.audit()
    v=[mul.check(h)for h in (3,6)]
    tests=[
        fail(lambda:orbits.audit(W=('1221100100',*orbits.W[1:]))),
        fail(lambda:orbits.audit(cover=orbits.COVER.replace('0000:2','0000:1'))),
        fail(lambda:mul.check(2))]
    cuts=[online.bounds(k,b)for b in (False,True)for k in (1,2,3,4)]
    need(cuts[1]['bits'][1:]==[11,12,12,12] and cuts[-1]['bits'][1:]==[23,24,24,24],
         'bit-level gap')
    return dict(upper_bounds=a,all_subgroups=H,orbits=t,certificates=v,
                negative=tests,prices=cuts,crossing=[orbits.crossing(b)for b in (False,True)])
def full():
    print('CHECK independent LRAT + RUP',flush=True)
    p=[lower.check(e,rigid=k)for e in (False,True)for k in (False,True)]
    need([a['steps']for a in p]==[42373,55904,3796,12068],'steps')
    print('CHECK permutation classes, lifts, coupled subgroups',flush=True)
    t=counts.audit()
    h=torsion.audit()
    need(all(a['generators']==b['generators']for a,b in zip(t['records'],h['records'])),
         'different subgroup order')
    need(t['orbits']=={8:26,9:72,10:195},'wrong classes')
    c=coupled.audit()
    need([z['subgroups']for z in c['census']]==[6,60,904],'coupled census')
    o=online.audit()
    need(encode(command('orbits.py'))==encode([orbits.audit(),orbits.crossing(),orbits.crossing(True)]),
         'entry point')
    return dict(negative=p,extensions=t,online=o,coupled=c)
if __name__=='__main__':main()
