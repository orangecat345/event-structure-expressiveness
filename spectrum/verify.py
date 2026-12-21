"""Check Lean, exact LP certificates, and estimates without an optimizer."""
from pathlib import Path
from subprocess import check_output
import shutil, sys

ROOT=Path(__file__).resolve().parent
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    lean=shutil.which("lean")
    if not lean: raise RuntimeError("Put Lean 4.34.1 on PATH")
    for args in ([lean,'--version'],[lean,'Resource.lean'],[lean,'Multi.lean'],
                 [sys.executable,'-B','rate.py'],
                 [lean,'Selector.lean'],[sys.executable,'-B','selector.py'],
                 [lean,'SliceLoss.lean'],[sys.executable,'-B','slices.py'],
                 [sys.executable,'-B','packing.py'],[sys.executable,'-B','transport.py'],
                 [sys.executable,'-B','multistart.py'],[sys.executable,'-B','estimate.py']):
        out=check_output(args,cwd=ROOT,encoding="utf8")
        if "sorryAx" in out or "warning:" in out: raise RuntimeError(out)
        print(out,end='',flush=True)
