from overlap import *
import lzma, hashlib, subprocess, tempfile
from erase import rup


def proof(s, key):
    b = s.byte()
    save = LOC / (key + ".lrat.xz")
    with tempfile.TemporaryDirectory() as t:
        stem = Path(t) / key
        c = stem.with_suffix(".cnf")
        l = stem.with_suffix(".lrat")
        c.write_bytes(b)
        l.write_bytes(lzma.decompress(save.read_bytes()))
        print("RUP", key, len(s.F), flush=True)
        n = rup(s.F, l)
        print("Lean", key, n, flush=True)
        r = subprocess.run(
            [sat_tool("lean"), "--run", str(BASE.parent / "ChartLRAT.lean"), str(stem)],
            cwd=t,
            capture_output=True,
            timeout=900,
        )
        ok = [h.split() for h in r.stdout.splitlines() if h.startswith(b"OK ")]
        need(
            not r.returncode and len(ok) == 1 and int(ok[0][1]) == len(s.F) and int(ok[0][2]) == n > 0,
            "Lean LRAT " + (r.stdout + r.stderr).decode(errors="replace")[:400],
        )
    return dict(
        key=key,
        variables=len(s.ids),
        clauses=len(s.F),
        steps=n,
        cnf=hashlib.sha256(b).hexdigest(),
        proof=hashlib.sha256(save.read_bytes()).hexdigest(),
        checked=["Python", "Lean LRAT"],
    )
