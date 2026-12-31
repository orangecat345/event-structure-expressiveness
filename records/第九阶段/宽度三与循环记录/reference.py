"""Local sources for the three-register-width study. No source inputs are modified."""
from pathlib import Path
import os
import sys
HERE = Path(__file__).resolve().parent
ROOT = Path(os.getenv("CYCLE_RESEARCH", HERE.parent / "事件结构谱分类" / "合成算术上同调")).resolve()
for folder in ('最优表', '两份两码', '两码与截面'):
    sys.path.insert(1, str(ROOT / folder))
def demand(flag, *what):
    if not flag: raise AssertionError(what)
