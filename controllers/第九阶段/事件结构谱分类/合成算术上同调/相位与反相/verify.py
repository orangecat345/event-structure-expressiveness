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


import phasecut as P,pareto, prefix,cubic,equalcuts,pairgraph,auditpins,budget
from basis import need

def extra():
    return set(BASE.glob('*.ges.json'))|{BASE.parent/'basis.py',prefix.DEFAULT}|{
        prefix.WM/v for v in ('common.py','blind.py','distances.py','horizon.py',
        'OrbitExact.lean','OrbitOwner.lean','OrbitTone.lean','OrbitFork.lean',
        'OrbitColors.lean','OrbitFan.lean')}

def smoke():
    a=auditpins.triangle()
    need(command('prefix.py')==encode_and_decode(a['proofs'][0]),'signed edges')
    q=[command('budget.py',f+'.ges.json','--max-sources','7')for f in ('bridge','petersen')]
    need([u['choice']['pins']for u in q]==[13,15] and all(u['reads']==81 for u in q),'source cap')
    need(q[0]['choice']['ratio']is None,'scalarized')
    f=command('pareto.py','3','0','1','1','1','2','7','--max-sources','3')
    need(f['choice']['pins']==5 and not f['choice']['ratio'],'missed interior')
    need(auditpins.reject()==12,'malformed')
    return dict(triangle=a,two_graphs=q,unsupported=f,rejected=12)

def encode_and_decode(v):return json.loads(encode(v))

def full():
    print('CHECK fans and weighted cases',flush=True)
    f=auditpins.fans();s=auditpins.signed();g=auditpins.regular()
    need(f['instances']==682 and f['frontier']==819 and sum(s.values())==400 and
         g=={4:1,6:7,8:552},'sweep')
    print('CHECK pair supports, caps and clique reduction',flush=True)
    a=pairgraph.small()
    b=pairgraph.reduction_audit()
    need(a['simple']==814 and b['candidates']==1022,'graphs')
    print('CHECK two equal-cut inputs',flush=True)
    v=equalcuts.audit()
    for i,row in enumerate(v):
        q=budget.report(json.loads((BASE/f'same{i}.ges.json').read_bytes()),11)
        need(q['choice']['pins']==24-i and q['earliest_returns']==row['wait'],'full frontend')
    print('CHECK all stable commands in the two cubic examples',flush=True)
    u=cubic.audit()
    need(sum(t['checks']['columns']for t in u.values())==34943272,'stable tests')
    return dict(small=f,signs=s,regular=g,pairs=a,clique=b,cubic=u,equal=v,
                large=auditpins.asymptotic())
if __name__=='__main__':main()
