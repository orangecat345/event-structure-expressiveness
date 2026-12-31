"""Load older reduced-graph definitions only. No old code is written."""
import sys,os
from pathlib import Path
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
REF=Path(os.environ.get('STRICT_RESEARCH',HERE.parents[2]/'第八阶段'/'expressiveness')).resolve()
sys.path.append(str(REF/'lift'))
def demand(ok,*witness):
    if not ok:raise AssertionError(witness)
