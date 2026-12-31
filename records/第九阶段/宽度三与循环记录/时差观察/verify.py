"""Compare timing evidence with the frozen tables. Pure Python except Lean.
--quick only uses the portable records. --archive also re-reads the original
R04/R06 raw logs, RTL bindings and example wave. Does not run remote tools.
"""
from pathlib import Path
import argparse,json,lzma,hashlib,tempfile,shutil,os,re,subprocess
import meter,readings,pins,transfer,proofcheck,reader_data,prefixcheck
from meter import need
BASE=Path(__file__).resolve().parent
E=BASE/'evidence'
LOCK=E/'checks.json'
TREE=BASE.parent/'纸带'/'DecisionTree.lean'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def source():
    src=sorted(f for f in BASE.iterdir()if f.suffix in ('.lean','.py'))
    extra=sorted(p for p in E.iterdir()if p!=LOCK and p.is_file())
    return {**{p.relative_to(BASE).as_posix():sha(p)for p in src+extra},'../纸带/DecisionTree.lean':sha(TREE)}
def formal():
    bin='lean.exe'if os.name=='nt'else'lean'
    std=Path.home()/'.cache'/'guard-lean'/'lean-4.34.1-windows'/'bin'/bin
    cmd=os.getenv('LEAN',os.getenv('LEAN_EXE',str(std)if std.exists()else 'lean'))
    out={}
    with tempfile.TemporaryDirectory()as temp:
        for f in [TREE,BASE/'Timing.lean',BASE/'Prefix.lean',BASE/'Simultaneous.lean',BASE/'Boundaries.lean']:
            shutil.copyfile(f,Path(temp)/f.name)
            src=f.read_text('utf8')
            need(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx)\b',src))
            r=subprocess.run([cmd,f.name,'-o',f.stem+'.olean'],capture_output=True,encoding='utf8',
                            cwd=temp,env=dict(os.environ,LEAN_PATH=temp))
            need(r.returncode==0 and not r.stderr,r.stdout,r.stderr)
            check=[]
            for s in r.stdout.splitlines():
                m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s)
                need(m is not None,s)
                uses=(m[2].split(', ')if m[2]else [])
                need(set(uses)<={'propext','Classical.choice','Quot.sound'},m[1])
                check.append([m[1],uses])
            need(len(check)==src.count('#print axioms')>0)
            out[f.name]=check
    need(sum(len(a)for k,a in out.items()if k!=TREE.name)==30)
    return out
def observe(archive):
    a=readings.run(archive=archive)
    b=pins.run(archive=archive)
    c=transfer.run()
    book=reader_data.make()
    if reader_data.BOOK.exists():need(book==reader_data.BOOK.read_bytes())
    return dict(fifo=a['totals'],grid=a['calibration'],additional=a['additional'],pins=b,combined=c['totals'],
        first_side=readings.digest(book))
def fresh_optimization(table):
    import sensors,precision,online,signals,alphabet,monitor
    a=sensors.run()
    b=precision.run()
    c=online.run()
    d=signals.run()
    e=alphabet.run()
    trees=monitor.selftest(table)
    return dict(precise=len(trees),labels=a['labels'],
        worst={k:z['none']['min_lead']for k,z in c.items()},
        tariffs={k:len(u['tariffs'])for k,u in e.items()},
        curves={k:len(s['shared'])for k,s in d.items()})
def run(write=False,quick=False,archive=False):
    raw={}if write else json.loads(LOCK.read_bytes())
    data={}
    def stage(k,fn):
        result=fn()
        v=json.loads(json.dumps(result))
        if not write:need(v==raw[k],k)
        data[k]=v
        print(k,'OK',flush=True)
        return result
    stage('sources',source)
    stage('observations',lambda:observe(archive))
    table=stage('precision',proofcheck.check)
    stage('deadlines',prefixcheck.audit)
    if quick:return
    import intervals
    stage('interval_piercing',meter.test)
    stage('fresh_trees',lambda:fresh_optimization(table))
    stage('ideal_model',intervals.run)
    stage('formal',formal)
    if write:LOCK.write_bytes(readings.pack(data))
    else:need(set(data)==set(raw))
    print(LOCK.name,sha(LOCK))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    a=p.add_mutually_exclusive_group()
    a.add_argument('--write',action='store_true')
    a.add_argument('--quick',action='store_true')
    p.add_argument('--archive',action='store_true')
    run(**vars(p.parse_args()))
