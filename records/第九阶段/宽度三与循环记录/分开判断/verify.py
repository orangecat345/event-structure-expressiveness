"""Check the communication results from source. Requires Python 3.11+.
Default also compiles Lean 4.34.1 in a fresh temp folder. No network access.
"""
from pathlib import Path
import argparse,hashlib,json,re,os,tempfile,subprocess,shutil,time
import checks
from spectrum import need
BASE=Path(__file__).resolve().parent
UP=BASE.parent/'时差观察'/'一皮秒'/'准入'
LOCK=BASE/'checks.json'
PRIOR={'Contracts':16,'Profiles':21,'Directed':12,'Entry':14}
MODULES={'Guard':10,'Talk':0,'Eleven':12,'Threshold':9}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def sources():
    z=UP/'evidence'/'checks.json'
    need(sha(z)=='adf51f9ac2e7fa3f2a50e26d4fcf2cc3eddec632fdad258ffa05b3cc39a5bf72')
    files=json.loads(z.read_bytes())['sources']
    for f in PRIOR:need(sha(UP/(f+'.lean'))==files[f+'.lean'])
    return dict(upstream=sha(z),code={p.name:sha(p)for p in sorted(BASE.iterdir())
                if p.suffix in {'.py','.lean'}})
def formal():
    default=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/'lean.exe'
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(default) if default.exists()else'lean'))
    out={}
    with tempfile.TemporaryDirectory()as temp:
        for name,n in (PRIOR|MODULES).items():
            f=(UP if name in PRIOR else BASE)/(name+'.lean')
            src=f.read_text('utf8')
            need(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b',src),f)
            shutil.copyfile(f,Path(temp)/f.name)
            r=subprocess.run([cmd,f.name,'-o',name+'.olean'],env=dict(os.environ,LEAN_PATH=temp),
              cwd=temp,capture_output=True,encoding='utf8',timeout=900)
            need(r.returncode==0 and not r.stderr,f,r.stdout[-750:],r.stderr[-500:])
            lines=out[name]=[]
            for t in r.stdout.splitlines():
                a=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",t)
                need(a,t)
                deps=a[2].split(', ') if a[2]else[]
                need(set(deps)<={'propext','Quot.sound','Classical.choice'})
                lines.append([a[1],deps])
            need(len(lines)==src.count('#print axioms')==n)
            print('Lean',name,n,flush=True)
    return out

def run(args):
    need(__debug__)
    start=time.perf_counter()
    expected=None if args.write else json.loads(LOCK.read_bytes())
    got={}
    for k,fn in [('sources',sources),('quotients',checks.residuals),
       ('packets',checks.packets),('finite_gap',checks.gap),('trials',checks.trials),
       ('tables',lambda:[checks.mask(n)for n in range(1,5)]),('formal',formal)]:
        if args.quick and k=='formal':continue
        result=got[k]=json.loads(json.dumps(fn()))
        if expected is not None:need(result==expected[k],k)
        print('PASS',k,round(time.perf_counter()-start,1),'seconds elapsed',flush=True)
    if args.write:
        need(got['sources']==sources())
        LOCK.write_bytes((json.dumps(got,indent=1,sort_keys=True,ensure_ascii=False)+'\n').encode('utf8'))
    elif not args.quick:need(got==expected)
    print('checks.json',sha(LOCK))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument('--quick',action='store_true',help='skip only Lean')
    g.add_argument('--write',action='store_true',help='regenerate lock after source inspection')
    run(p.parse_args())
