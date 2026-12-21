"""Rebuild the context experiments with no external Python package."""
from pathlib import Path
import subprocess

import binary
import lift


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ['--version','Context.lean']:
        log=subprocess.check_output(['lean',arg],cwd=Path(__file__).resolve().parent,encoding='utf8')
        if 'sorryAx' in log or 'warning:' in log:raise RuntimeError(log)
        print(log,end='')
    lift.check()
    binary.check()


if __name__=='__main__':check()
