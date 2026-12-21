"""Check the follow-up studies. The original paper has its own Lake and Python checks."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def run(folder, *argv):
    print('Checking',folder,*argv[1:],flush=True)
    return subprocess.check_output(argv,cwd=ROOT/folder,encoding='utf-8')

def compare(folder, output, skip_version=False, filename='results.txt'):
    lines=output.splitlines()
    reference=(ROOT/folder/filename).read_text(encoding='utf8').splitlines()
    if skip_version:
        if not lines[0].startswith('Lean (version 4.34.1,'):
            raise RuntimeError(lines[0])
        lines,reference=lines[1:],reference[1:]
    if lines!=reference:
        # Compiler-specific search orders and Lean builds may change the log.
        import difflib
        print('\n'.join(difflib.unified_diff(reference,lines,n=1)))
        raise RuntimeError('Check the difference from the reference output.')
    print(folder,'matches the recorded results.',flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization.')
    d='representation'
    py=[sys.executable,'-B']
    output=run(d,'lean','--version')
    for src in ('Cover.lean','Tensor.lean'):
        output+=run(d,'lean',src)
    if 'sorryAx' in output or 'warning:' in output:
        raise RuntimeError(output)
    census=json.loads(run(d,*py,'check.py'))
    if census!=json.loads((ROOT/d/'census.json').read_text(encoding='utf8')):
        raise RuntimeError('Census mismatch')
    for script in ('verify.py','products.py'):
        output+=run(d,*py,script)
    compare(d,output,True)
    compare('concurrency',run('concurrency',*py,'verify.py'),True)
    compare('spectrum',run('spectrum',*py,'verify.py'),True)
    compare('construction',run('construction',*py,'verify.py'),True)
    compare('translation',run('translation',*py,'verify.py'),True)
    compare('testing',run('testing',*py,'verify.py'),True)
    compare('width3',run('width3',*py,'verify.py'),True)
    compare('stability',run('stability',*py,'verify.py'),True)
    compare('recovery',run('recovery',*py,'verify.py'),True)
    compare('lift',run('lift',*py,'verify.py'),True)
    compare('lift',run('lift',*py,'mixed.py'),True,'mixed.txt')
    compare('contexts',run('contexts',*py,'verify.py'),True)
