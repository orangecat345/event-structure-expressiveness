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


import monodromy as M, moduli, wreath,transport
from basis import need
SOURCE=BASE.parent
RELY={'':'fa457a843f6b69d6fd6a8774c4a5cb7ab44b309a24a5f120b61492a6bfebc219',
      '联合划分':'6517a1eb16292f5afc6e27ca8df24b2975a83d289226fbd3d6d0c3a7a8eb0f10',
      '对称性':'49a1d7a6ac0fbbd145edd7b55938acb4c16bb7468aba7c19b1e5ac02a405b3a5'}
def extra():
    paths=set()
    for item,key in RELY.items():
        f=SOURCE/item/'verified.json'
        need(digest(f)==key,'reference changed')
        paths.add(f)
        for name,h in json.loads(f.read_bytes())['inputs'].items():
            p=ROOT/name
            need(digest(p)==h,'dependency changed: '+name)
            paths.add(p)
    return paths

def bad(task):
    try:M.run(task)
    except ValueError:return True
    raise ValueError('malformed input accepted')

def smoke():
    d=M.difference()
    need(command('monodromy.py')==d,'program')
    bads=[bad({}),bad(dict(copies=0,generators=[]))]
    for k,v in [('perm',[0,1,2,2]),('sign',[1]*3),('sign',[1,1,0,1]),('shift',[3]*4)]:
        g=M.example(0);g['generators'][0][k]=v;bads.append(bad(g))
    t=M.run(dict(copies=1,generators=[dict(perm=[0],sign=[-1],shift=[j])for j in (0,1)]))
    need(t['obstruction']and len(t['components'][0]['witness'])==2,'reflections')
    big=M.run(dict(copies=256,generators=[
        dict(perm=list(range(1,256))+[0],sign=[1]*256,shift=[0]*255+[1])]))
    need(big['bad']==256 and big['price']['result']=='open','scope')
    w=transport.check()
    need(w['rate']=='87/2','wrong rate')
    vals=[M.bounds(i,1)for i in range(1,6)]
    need([q['result']for q in vals]==['exceeds']*4+['open'],'window')
    return dict(witness=d,rejected=bads,reflect=t,large_word=big['components'][0]['witness'],
                lower=vals,certificate=w)

def full():
    stats=[]
    for i,n in enumerate((6,112,4164,278492),1):
        print('CHECK signed affine lifts, orbits and roots',i,flush=True)
        a=wreath.census(i)
        need(a['groups']==n and a['bad'][0]==(4,58,1774,95107)[i-1],'census')
        need(a['minimum_orbit'][1]==a['bad'][0] and sum(a['size'].values())==n,'counts')
        stats.append(a)
    need(stats[-1]['digest']=='c3117006bedafbc0dbd2fb1dcbe51640762a5564f3ad49118979fc6f6a1339f6','group list')
    print('CHECK odd and even moduli',flush=True)
    t=moduli.audit()
    need(t['double']==145536,'two-coordinate sweep')
    return dict(census=stats,cycles=t)

if __name__=='__main__':main()
