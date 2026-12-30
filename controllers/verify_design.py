"""Recompute the design audit. Requires Python 3.11+ and, by default, Lean 4.34.1."""
from pathlib import Path
from tempfile import TemporaryDirectory
from copy import deepcopy
import argparse, os, re, shutil, subprocess, sys
import audit, replay
from design import require, walk

HERE = Path(__file__).resolve().parent


def rejection(f):
    try:
        f()
    except ValueError:
        return
    raise ValueError('expected rejection')


def interfaces():
    for name, count, width in [('history',280,2), ('erased',272,1)]:
        m = audit.example(name)
        full = audit.audit(m,cap=count,dump=True)
        require(full['status']=='PASS' and full['pairs']==count and full['width']==width, name)
        require(audit.audit(m,cap=count-1)['status']=='UNKNOWN','cutoff')
        for w in full['witnesses']:
            require(walk(m,w['path'])==(full['max_width_cut'],w['code']),'reported path')
        cert = full['certificate']
        require(audit.certificate(m,cert)==width, 'certificate width')
        rejection(lambda: audit.certificate(m,cert[:-1]))
        rejection(lambda: audit.certificate(m,cert+[[0,0,0]]))
        missing = deepcopy(m)
        missing['table'][m['start']]['next'][0] = None
        fail = audit.audit(missing)
        require(fail['status']=='FAIL' and fail['path']==['T1'], 'missing legal step')
        malformed = deepcopy(m)
        malformed['table'][0]['out'] = [8,0,0,0]
        rejection(lambda: audit.audit(malformed))
    fail = audit.audit(audit.example('window57'))
    require(fail['status']=='FAIL' and len(fail['path'])==17, 'horizon failure')
    for opts,code in [([],0),(['--case','window57'],1),(['--max-pairs','272'],2),
                      (['--max-width','1'],3),(['--max-pairs','0'],4)]:
        c = subprocess.run([sys.executable,'-B','audit.py',*opts],cwd=HERE,capture_output=True)
        require(c.returncode==code,'CLI status '+str(opts))
    print('PASS exact pair certificates, omitted pair, excess pair, malformed row, failure and cutoff',flush=True)


def lean():
    default = Path.home()/'.cache/guard-lean/lean-4.34.1-windows/bin/lean.exe'
    exe = os.getenv('LEAN') or (str(default) if default.exists() else shutil.which('lean'))
    require(exe and '4.34.1' in subprocess.check_output([exe,'--version']).decode(), 'set LEAN to Lean 4.34.1')
    file = 'ControllerAudit.lean'
    with TemporaryDirectory() as folder:
        src = HERE/file
        shutil.copyfile(src,Path(folder)/file)
        env = {**os.environ, 'LEAN_PATH':folder}
        r = subprocess.run([exe,'-o','ControllerAudit.olean',file],cwd=folder,capture_output=True,env=env,timeout=180)
        log = (r.stdout+r.stderr).decode('utf8')
        require(r.returncode==0 and not re.search('sorry|warning|error',log,re.I),log)
        expected = {'least','sound','complete','budget','one_code','fold_frontier','functional','recode_ne'}
        found = set(re.findall(r"'ControllerAudit[.](\w+)' (?:does not depend on any axioms|depends on axioms: \[propext\])",log))
        require(found==expected,log)
        print(log, end='', flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--python-only', action='store_true')
    opt = cli.parse_args()
    replay.certificates([replay.LAB/p for p in replay.ORDER]+[replay.ADAPT])
    replay.manifest()
    interfaces()
    env = {**os.environ, 'PYTHONUTF8':'1'}
    env.pop('PYTHONPATH',None)
    for name in ('design','faults','batch_audit','horizon_test'):
        subprocess.run([sys.executable,'-B','-u',name+'.py','--check'],cwd=HERE,env=env,check=True)
    if not opt.python_only:
        lean()
    print('PASS design checks', 'Python only' if opt.python_only else 'with Lean',flush=True)


if __name__=='__main__':
    main()
