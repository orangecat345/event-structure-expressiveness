from pathlib import Path
import json
import hashlib

HERE = Path(__file__).resolve().parent
GUARD = HERE.parents[1]
OLD = HERE.parent/'行为到电路'
SNAP = GUARD/'eda_fifo_validation'/'base_snapshot_20260914'
CAND = GUARD/'R-GES几何下界'/'WaitMerge_C'
V3 = GUARD/'第六阶段'/'v3_verifier_and_compiler_workbench'


def need(cond, reason):
    if not cond:
        raise ValueError(reason)


def read(p):
    return Path(p).read_text(encoding='utf-8-sig')


def load(p):
    return json.loads(read(p))


def encoded(data):
    return json.dumps(data,ensure_ascii=False,sort_keys=True,indent=2)+'\n'


def digest(x):
    return hashlib.sha256(x if isinstance(x,bytes) else Path(x).read_bytes()).hexdigest()


def origin(*files):
    return {Path(f).relative_to(GUARD).as_posix():digest(f) for f in files}

