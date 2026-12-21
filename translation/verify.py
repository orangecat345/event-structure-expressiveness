"""Replay the translation theorems' Lean lemmas and finite checks."""
from pathlib import Path
import subprocess,sys

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for cmd in (['lean','--version'],['lean','Translation.lean'],[sys.executable,'-B','audit.py']):
        output=subprocess.check_output(cmd,cwd=Path(__file__).parent,encoding='utf8')
        if 'warning:' in output or 'sorryAx' in output:raise RuntimeError(output)
        print(output,end='',flush=True)
