"""Replay with Python 3.10+ and a clean Lean 4 build. No solver downloads."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shutil,subprocess,sys

BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[1]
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
    return json.loads(subprocess.check_output([sys.executable,'-B','lab.py',*args],cwd=BASE,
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

import basis,rankcounts,forest,condition,adaptive,challenge,audit,pricing
import returns,order,erase,multiplier,transport,monitor
from basis import need

def extra():
    w=audit.WM
    return {BASE/'local_witnesses.json',BASE/'local_44.lrat.xz'}|{w/f for f in ('common.py','taps.py','distances.py','blind.py','out/observed.json')} | set((w/'out').glob('observed-*.poset.json'))

def must_fail(f,*args):
    try:f(*args)
    except (ValueError,KeyError):return
    raise ValueError('malformed case passed '+str(f))

def smoke():
    x=command('--n','3','--late','3','5','6','--cut','1')
    y=command('--n','3','--late','3','3','7','--cut','1')
    need(x['ranks']['anonymous']==y['ranks']['anonymous']==[8,6,3,1] and
         x['ranks']['price']['external']==12 and y['ranks']['price']['external']==13,'shared census')
    z=command('--n','8','--late','255','--detail')
    need(z['forest']['late']==[255] and z['census']['total']==257,'eight input')
    q=command('--observed')
    need(q==audit.observed(),'poset CLI')
    v=command('--n','96','--bounds','9')
    need(v['lower']==96*9-36,'budget')
    with TemporaryDirectory() as d:
        p=Path(d)/'example.json'
        def run(a,t):
            p.write_bytes(encode(t))
            return command(a,str(p))
        need(run('--forest',z['census'])['late']==[255],'forest CLI')
        need(run('--marked',dict(n=8,counts=rankcounts.measure(8,[255],1)))['late']==[255],'marked CLI')
        need(run('--work',dict(n=8,m=1,work=dict(z['budget']['tests'])))['late']==[255],'wait CLI')
    e=z['census']
    must_fail(forest.recover,{i:t for i,t in e.items() if i not in ('full','empty')})
    must_fail(forest.recover,dict(e,full=3))
    must_fail(forest.recover,dict(e,pairs=e['pairs'][:-1]))
    must_fail(rankcounts.census_decode,3,{0:[8,6,3,1]})
    must_fail(basis.sample,3,[6,7],0,2)
    must_fail(adaptive.recover,4,3,lambda s:0)
    must_fail(condition.report,3,7)
    def post(*args):
        return json.loads(subprocess.check_output([sys.executable,'-B','monitor.py',*args],cwd=BASE,
                           timeout=180,env={**os.environ,'PYTHONUTF8':'1'}))
    four=post('--four','--detail')
    eight=post('--eight','--detail')
    need(encode(four)==encode(returns.four())and encode(eight)==encode(monitor.compare(True)),'monitor CLI')
    need(post('--late','1','3','6','6','6','7')['exact']==23,'context parse')
    need(post('--late','3','3','5','5','6','6','7','7')['erased']==45,'eight parse')
    need(post('--late','3','5','6')['exact']==8,'triangle')
    need(post('--late','0','0','--detail')['exact']==1,'isolated')
    run=post('--copies','14')
    need(run['powers'][6]['guaranteed_bit_gain']==1,'seven copies')
    must_fail(returns.additive,returns.TRI,[(1,)]*4)
    must_fail(returns.lift,(3,5,6),3,4)
    must_fail(returns.counted,(1,),(2,),[[(0,)],[(1,),(2,)]])
    must_fail(order.dual,order.DUAL.replace('3 v 0000','4 v 0000'))
    must_fail(multiplier.verify,multiplier.FLOOR.replace('594 v 0000','595 v 0000'))
    must_fail(transport.check,transport.CERT.replace('8 0000','9 0000'))
    must_fail(erase.semantic,44,[0],set())
    must_fail(erase.semantic,44,[0],{(0,1)})
    with TemporaryDirectory() as d:
        fake=Path(d)/'bad.lrat'
        fake.write_bytes(b'2 0 1 0\n')
        must_fail(erase.rup,[(1,)],fake)
    return dict(left=x,right=y,parity=z,observed=q,rejected=16,
                four=four,eight=eight,products=run)

def full():
    print('CHECK signed integer inversions and widths',flush=True)
    t=dict(prices=pricing.test(),profiles=audit.small(),pairs=audit.pairs(),short=rankcounts.small_prices(),
           bases=audit.plan_test(),isolation=audit.isolated(),reference=audit.cross(),
           benchmarks=audit.benchmarks())
    print('CHECK unconditional and conditioned forests',flush=True)
    t['structural']=audit.structures()
    print('CHECK minimax, decision trees, colorability, online tests',flush=True)
    t['adaptive']=challenge.games()
    print('CHECK exchanges and star extensions',flush=True)
    t['exchange']=returns.audit()
    print('CHECK chart filtration and independent LRAT',flush=True)
    t['charts']=erase.filtration(True)
    return t

if __name__=='__main__':main()
