"""Replay with Python 3.10+ and a clean Lean 4 build. No solver downloads."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, re, shutil, subprocess, sys

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]


def digest(x):
    return hashlib.sha256(x if isinstance(x, bytes) else x.read_bytes()).hexdigest()


def encode(x):
    return (
        json.dumps(json.loads(json.dumps(x)), sort_keys=True, indent=2, ensure_ascii=False) + "\n"
    ).encode("utf8")


def modules():
    order = {}

    def visit(src):
        name = src.stem
        if name in order:
            need(order[name] == src, "module name clash")
            return
        for t in re.findall(r"^import ([A-Za-z0-9_]+)", src.read_text(encoding="utf-8-sig"), re.M):
            if t == "Std":
                continue
            c = [
                base / (t + ".lean")
                for base in (BASE, BASE.parent / "两种方向与奇圈")
                if (base / (t + ".lean")).exists()
            ]
            need(len(c) == 1, "missing or ambiguous module " + t)
            visit(c[0])
        order[name] = src

    for p in sorted(BASE.glob("*.lean")):
        visit(p)
    return order


def lean(order):
    fb = Path.home() / ".cache" / "guard-lean" / "lean-4.34.1-windows" / "bin" / "lean.exe"
    exe = os.getenv("LEAN") or (str(fb) if fb.exists() else shutil.which("lean"))
    need(exe, "set LEAN to the path of the Lean 4 executable")
    version = subprocess.check_output([exe, "--version"]).decode().split(",")[0].rstrip(")") + ")"
    ax = {}
    with TemporaryDirectory() as tmp:
        for name, src in order.items():
            file = name + ".lean"
            shutil.copyfile(src, Path(tmp) / file)
            r = subprocess.run(
                [exe, "-o", name + ".olean", file],
                cwd=tmp,
                capture_output=True,
                timeout=240,
                env={**os.environ, "LEAN_PATH": tmp},
            )
            s = (r.stdout + r.stderr).decode("utf8", errors="replace")
            need(
                not r.returncode and not re.search("sorry|warning|error", s, re.I), file + " " + s[:1200]
            )
            axioms = {
                t: [z.strip() for z in a.split(",")]
                for t, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s)
            }
            axioms.update({t: [] for t in re.findall(r"'([^']+)' does not depend on any axioms", s)})
            expected = re.findall(r"^#print axioms (\S+)", src.read_text(encoding="utf8"), re.M)
            need(
                axioms
                and set(axioms) == set(expected)
                and all(
                    set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in axioms.values()
                ),
                file + " " + s[:1600],
            )
            ax[name] = axioms
    print("LEAN", version, len(order), sum(map(len, ax.values())), flush=True)
    return dict(version=version, axioms=ax)


def command(*args):
    return json.loads(
        subprocess.check_output(
            [sys.executable, "-B", *args], cwd=BASE, timeout=180, env={**os.environ, "PYTHONUTF8": "1"}
        )
    )


def main():
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument(
        "--quick", action="store_true", help="only recheck inputs, smoke tests and stored results"
    )
    mode.add_argument("--write", action="store_true", help="store a fresh full replay")
    a = cli.parse_args()
    files = record()
    leaf = BASE / "verified.json"
    old = None if a.write else json.loads(leaf.read_bytes())
    if old:
        need(files == old["inputs"], "changed sources, re-audit before replacing evidence")
    checks = smoke()
    if a.quick:
        proof = old["lean"]
        extended = old["extended"]
    else:
        proof = lean(modules())
        extended = full()
    result = dict(
        inputs=files,
        lean=proof,
        smoke=checks,
        extended=extended,
        extended_sha256=digest(encode(extended)),
    )
    need(files == record(), "inputs changed")
    for mod in list(sys.modules.values()):
        p = getattr(mod, "__file__", None)
        if p and Path(p).is_absolute() and ROOT in Path(p).parents and str(p).endswith(".py"):
            need(Path(p).relative_to(ROOT).as_posix() in files, "missing input " + p)
    b = encode(result)
    if a.write:
        leaf.write_bytes(b)
    need(leaf.read_bytes() == b, "certificate changed")
    print("PASS", "QUICK" if a.quick else "FULL", len(files), "files", digest(b))


from prime_task import need
from compare import compare
from grid import make
from proofcheck import rigidity, verify_faces
from symbolic import symbolic
from switches import exhaustive, verify_gadgets
from products import run


def record():
    files = set(BASE.glob("*.py")) | set(modules().values())
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in files}


def smoke():
    s = compare()
    a, b = s["before"], s["after"]
    need(a["d"] == 3 and b["d"] == 2 and a["codes"] == b["codes"] == 31, "bad pair")
    need(s["deleted"] == 1 and len(s["changed"]) == 2, "missing flip")
    return dict(short=s, products=run(), logic=verify_gadgets())


def full():
    T = []
    for r, f, s in [
        (3, False, True),
        (3, True, False),
        (3, True, True),
        (4, False, False),
        (5, False, False),
    ]:
        print("RECONSTRUCT", r, "fixed alphabet" if f else "short", "route", s, flush=True)
        w = compare(r, f, spine=s)
        need(w["before"]["d"] == 3 and w["after"]["d"] == 2, "coloring")
        if f:
            need(w["before"]["alphabet"] == 5 and w["deleted"] == 216, "wrong alphabet")
        T.append(w)
    small = command("compare.py", "--table")
    need(all(len(small[k]["structure"]["updates"]) == 299 for k in ["before", "after"]), "bad JSON")
    mixed = []
    for n, e in [(2, [(1, 0)]), (4, [(0, 2), (2, 1, 3), (0, 3, 1, 2)]), (3, [(1, 0, 2), (2, 0, 1)])]:
        for compact in (True, False):
            G = make(n, e, not compact)
            F = symbolic(G)
            mixed.append(
                dict(
                    **G.validate(),
                    **G.controller(),
                    **rigidity(G),
                    total_forbidden=len(F),
                    faces=verify_faces(G, True)
                )
            )
    return dict(pairs=T, switches=exhaustive(), mixed=mixed, table_sha256=digest(encode(small)))


if __name__ == "__main__":
    main()
