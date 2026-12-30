"""Replay with Python 3.10+ and a clean Lean 4 build. No solver downloads."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shutil,subprocess,sys

BASE=Path(__file__).resolve().parent
ROOT=BASE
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
    return json.loads(subprocess.check_output([sys.executable,'-B','probe.py',*args],cwd=BASE,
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


import readrows, minimax, cuts, orders, probe, middle
from readrows import bits,subsets,need
from math import comb
from collections import Counter
from itertools import combinations

def extra():return []

def smoke():
    q={}
    for m in ('cuts','two','three','core','middle'):
        q[m]=command('--example','8','--method',m)
        a=probe.replay(probe.example(8,7),m)
        need(q[m]['queries']==a['queries']and q[m]['batches']==list(map(len,a['phases'])),'CLI')
    need(q['cuts']['queries']==190,'eight cuts')
    with TemporaryDirectory()as d:
        p=Path(d)/'v.json'
        p.write_bytes(encode(probe.example(5,2)))
        need(command('--table',str(p),'--method','core','--detail')['table']==list(probe.example(5,2)),'table CLI')
    for bad in ([0], [1,0,0,0],[3,1,1,0],[7,0,5,4,3,2,1,0],[15-x for x in range(15)]):
        try:readrows.check(bad)
        except ValueError:pass
        else:raise ValueError('malformed')
    return dict(table=q,rejected=5)

def sample(n,h,kind=''):
    U=(1<<n)-1;H=(1<<h)-1
    p=1<<h if kind in ('parity','more') else 0
    q=(p<<1) if kind=='more' else 0
    T=U^H^p^q
    def allows(e,X):
        if e&H:
            A=H&~(2*e-1)
            D=(e-1)|p|q
            if X&A and T&~X:return False
            if X&T and (T|D)&~X:return False
        if e&(p|q):
            if X&H and not (T&-T)&X:return False
        return True
    return tuple(sum(e for e in bits(U^x) if allows(e,x)) for x in range(U+1))

def direct():
    summary={}
    for n in (2,3,4):
        hist=Counter()
        for W in minimax.configs(n,True):
            readrows.check(W)
            for m in ('middle','three','core','two','cuts'):
                a=probe.ask(n,W.__getitem__,m)
                need(a['table']==list(W),'table mismatch '+m)
                hist[m,a['queries']]+=1
            for j,F in enumerate((set(),{1},cuts.screen(n,'ends'))):
                a=cuts.compose(n,F,W.__getitem__)
                need(a['table']==list(W),'alternate cuts')
                hist['alternative'+str(j),a['queries']]+=1
        summary[n]=[[m,k,v]for (m,k),v in sorted(hist.items())]
    return summary

def larger():
    modes=[]
    for h,kind in [(0,''),(1,''),(2,''),(2,'parity'),(2,'more'),(3,'parity'),(4,''),(5,'more'),(9,'')]:
        n=h+5
        W=sample(n,h,kind)
        a=probe.replay(W,'middle')
        modes.append(dict(h=h,n=n,fixture=kind,actual=a['mode'],queries=a['queries']))
        need(a['partitions']['H'].bit_count()==h,'expected active set')
        for m in ('three','core','two'):
            r=probe.replay(W,m)
            if m=='three':need(r['queries']<=(1<<(n-1))+n+comb(n,2)+n*(n-1)**2//4,'three phases')
    need({r['actual']for r in modes}=={'pair','small','triangle','parity','large','drop','hub'},'uncovered mode')
    return modes

def chains():
    # Maximum penalty in the averaging argument for any binary rank pattern.
    out=[]
    for p in range(3,129):
        q=p-2
        def C(r):return comb(q,r)if 0<=r<=q else 0
        dp=[0,0]
        for i in range(1,q+1):
            dp=[max(dp),C(i)-C(i-2)+max(dp[0],dp[1]-C(i-1))]
        need(max(dp)<=C(q//2),'binomial bound')
        if p<12:out.append([p,3*((1<<q)-1)-C(q//2),max(dp)])
    return out

def full():
    print('CHECK exact decision trees',flush=True)
    t=dict(counts=minimax.run(),chains=chains())
    print('CHECK eight-column catalogue',flush=True)
    t['eight']=orders.eight()
    print('CHECK every through table through four events',flush=True)
    t['direct']=direct()
    print('CHECK upper-bound constructions',flush=True)
    t['larger']=larger()
    return t

if __name__=='__main__':main()
