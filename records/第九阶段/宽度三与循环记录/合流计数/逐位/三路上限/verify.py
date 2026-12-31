"""Reproduce the arbitrary-fanout three-writer result.
Quick: small exact enumeration, integer checks and concrete wiring.
Standard: also Lean and exact runner-up searches through ten inputs.
Deep: add the independent eleven-input search (several minutes)."""
from pathlib import Path
import argparse,json,time,os,sys,subprocess,hashlib,re
import gap,tiers,six
from gap import need
BASE=Path(__file__).resolve().parent
E=BASE/'evidence'
LOCK=E/'checks.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    files=sorted(p for p in BASE.iterdir()if p.suffix in ('.py','.lean'))
    files+=[BASE.parent/'evidence'/'checks.json',BASE.parent.parent/'join.py']
    for name in ('binary','exact','loss','profiles','stars','fan'):
        files.append(BASE.parent/(name+'.py'))
    return {Path(os.path.relpath(p,BASE)).as_posix():sha(p)for p in files}
def encode(d):
    return json.dumps(json.loads(json.dumps(d)),sort_keys=True,ensure_ascii=False,indent=1).encode()+b'\n'
def formal(name,expected):
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default)if default.exists()else'lean'))
    f=BASE/name
    raw=f.read_text('utf8')
    need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',raw))
    a=subprocess.run([cmd,f.name],cwd=BASE,capture_output=True,encoding='utf8',timeout=180)
    need(a.returncode==0 and not a.stderr,a.stdout[-600:],a.stderr[-300:])
    v=[]
    for line in a.stdout.splitlines():
        g=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        need(g,line)
        dep=g[2].split(', ')if g[2]else[]
        need(set(dep)<={'propext','Quot.sound','Classical.choice'})
        v.append([g[1],dep])
    need(len(v)==raw.count('#print axioms')==expected)
    return v

def base():
    a=six.families(5,3,14);b=six.families(6,3,26)
    need((a['spaces'],a['kept'],a['nodes'],a['wins'])==(353,115,1446,28))
    need((b['spaces'],b['kept'],b['nodes'],b['wins'])==(2462,1020,26833,10))
    return [a,b,gap.small()]
def levels(lo,hi):
    return [tiers.one(n,lamp)for n in range(lo,hi+1)for lamp in (True,False)]
def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    for t in ('quick','write','deep'):g.add_argument('--'+t,action='store_true')
    a=p.parse_args()
    need(__debug__)
    want=None if a.write else json.loads(LOCK.read_bytes())
    methods=[('sources',sources),('small',base),('bounds',gap.tables),('low',gap.factors),
             ('wiring',gap.wiring),('cases',lambda:levels(6,8)),('scale',lambda:formal('Scale.lean',8)),
             ('recover',lambda:formal('Recover.lean',9)),('more',lambda:levels(9,10)),
             ('eleven',lambda:levels(11,11))]
    result={};t=time.monotonic()
    for key,f in methods:
        if (a.quick and key in ('scale','recover','more')) or (key=='eleven'and not(a.deep or a.write)):continue
        result[key]=v=json.loads(encode(f()))
        if want is not None:need(want[key]==v,key)
        print('PASS',key,round(time.monotonic()-t,1),flush=True)
    need(result['sources']==sources())
    if a.write:LOCK.write_bytes(encode(result))
    elif a.deep:need(encode(result)==LOCK.read_bytes())
    print(sha(LOCK))
if __name__=='__main__':main()
