"""Reproduce the testing lemmas using the repository's Growth.lean as a module."""
from pathlib import Path
import tempfile,subprocess,os,sys

ROOT=Path(__file__).resolve().parent


def run(args,cwd=ROOT,env=None,show=True):
    result=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          encoding='utf8')
    if show or result.returncode:print(result.stdout,end='',flush=True)
    if result.returncode or 'sorryAx' in result.stdout or 'warning:' in result.stdout:
        raise RuntimeError('Failed: '+str(args[0]))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    run(['lean','--version'])
    with tempfile.TemporaryDirectory() as tmp:
        run(['lean','-o',str(Path(tmp)/'Growth.olean'),'Growth.lean'],
            ROOT.parent/'concurrency',show=False)
        run(['lean','Testing.lean'],env={**os.environ,'LEAN_PATH':tmp})
    if '--lean' not in sys.argv:run([sys.executable,'-B','audit.py'])
