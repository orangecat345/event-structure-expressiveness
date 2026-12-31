"""Access the audited four-dimensional catalog and build the crossing check."""
from pathlib import Path
import sys,os,random,subprocess,tempfile
HERE=Path(__file__).resolve().parent
P=HERE.parent/'七十六'
E=HERE/'evidence'
sys.path.insert(0,str(P))
import survey,batch,scores
from survey import F,need
def build(tmp,name='pair',root=HERE):
    # Stage ASCII include names for older Windows compilers.
    tmp=Path(tmp)
    for p in [P/'grid.hpp',HERE/'cross.hpp',root/(name+'.cpp')]:
        (tmp/p.name).write_bytes(p.read_bytes())
    old=survey.H
    try:
        survey.H=tmp
        return survey.compile_cpp(name,tmp)
    finally:survey.H=old
def cards():
    return sorted(scores.load(P/'evidence'/'minimal38.txt'))
def run(exe,masks):
    a=subprocess.run([str(exe)],input=batch.text(masks),capture_output=True,timeout=600)
    need(not a.returncode and not a.stderr,a.stderr[-500:])
    return a.stdout.replace(b'\r\n',b'\n')
