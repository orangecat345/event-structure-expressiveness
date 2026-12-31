"""Replay finite certificates. Python 3.10+, g++ and Lean 4.34.1.
--quick checks the compact proofs and family regressions without external tools.
"""
from pathlib import Path
import os,sys,tempfile,json,hashlib,subprocess,re,shutil,argparse
from incidence import require
import families,audit7
HERE=Path(__file__).resolve().parent
E=HERE/'evidence'
LOCK=E/'checks.json'
def digest(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def source():
    p=sorted(x for x in HERE.iterdir()if x.suffix in ('.py','.lean'))
    p.extend([E/'seven.json.xz'])
    checks={x.relative_to(HERE).as_posix():digest(x)for x in p}
    parent=HERE.parent/'evidence'/'verified.json'
    if parent.exists():checks['../evidence/verified.json']=digest(parent)
    return checks
def lean():
    bin='lean.exe' if os.name=='nt' else 'lean'
    base=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/bin
    cmd=os.getenv('LEAN',str(base)if base.is_file()else 'lean')
    out={}
    for f in sorted(HERE.glob('*.lean')):
        src=f.read_text('utf8')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src))
        r=subprocess.run([cmd,f.name],capture_output=True,encoding='utf8',cwd=HERE)
        require(not r.returncode and not r.stderr,r.stdout,r.stderr)
        parsed=[]
        for line in r.stdout.splitlines():
            m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
            require(m,line)
            uses=m.group(2).split(', ')if m.group(2)else []
            require(set(uses)<={'propext','Classical.choice','Quot.sound'})
            parsed.append([m.group(1),uses])
        require(len(parsed)==src.count('#print axioms')>0)
        out[f.name]=parsed
    return out
def normalize(obj):return json.loads(json.dumps(obj))
def run(write=False,quick=False):
    old={}if write else json.loads(LOCK.read_bytes())
    data={}
    def stage(k,fn):
        obj=normalize(fn())
        if not write:require(obj==old.get(k),'mismatch',k)
        print(k,'OK',flush=True)
        data[k]=obj
    stage('inputs',source);stage('families',families.check)
    stage('sevens',lambda:audit7.audit(E/'seven.json.xz'))
    if quick:return
    import sevens,relay,lengths,window_cases
    stage('reconstruct_trees',sevens.run)
    stage('lean',lean);stage('relay',relay.run);stage('lengths',lengths.run)
    with tempfile.TemporaryDirectory()as tmp:stage('window',lambda:window_cases.run(tmp))
    if write:LOCK.write_text(json.dumps(data,ensure_ascii=False,indent=1,sort_keys=True)+'\n',encoding='utf8',newline='\n')
    else:require(set(data)==set(old))
    print(LOCK.name,digest(LOCK))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--write',action='store_true')
    g.add_argument('--quick',action='store_true')
    opts=p.parse_args()
    run(opts.write,opts.quick)
