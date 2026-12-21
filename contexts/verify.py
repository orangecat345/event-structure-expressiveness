"""Rebuild the context experiments with no external Python package."""
from pathlib import Path
import subprocess

import binary
import lift
import static_test
import tree
import small_tree


def check():
    if not __debug__:raise RuntimeError('Enable assertions')
    for arg in ['--version','Context.lean','Static.lean']:
        log=subprocess.check_output(['lean',arg],cwd=Path(__file__).resolve().parent,encoding='utf8')
        if 'sorryAx' in log or 'warning:' in log:raise RuntimeError(log)
        print(log,end='')
    lift.check()
    binary.check()
    static_test.main()
    tree.check()
    small_tree.check()


if __name__=='__main__':check()
