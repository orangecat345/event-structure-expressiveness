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
            c = [base / (t + ".lean") for base in (BASE,) if (base / (t + ".lean")).exists()]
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


def record():
    paths = set(BASE.glob("*.py")) | set(BASE.glob("*.lean")) | set(extra())
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in paths}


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


import centre, labelled, shadow, routes, upper
from centre import need


def extra():
    A = BASE.parent
    return [
        A / k
        for k in [
            "basis.py",
            "order.py",
            "returns.py",
            "erase.py",
            "ChartLRAT.lean",
            "两码与截面/front.py",
            "两码与截面/directed.py",
            "两码与截面/verified.json",
            "回程与记忆/cycle.py",
            "回程与记忆/certificate.py",
            "联合划分/verified.json",
            "两份两码/layout.py",
            "两份两码/partners.py",
            "两份两码/verified.json",
            "真实分叉/cones.py",
            "真实分叉/packing.py",
            "真实分叉/verified.json",
            "三份两码/planes.py",
            "三份两码/verified.json",
            "三份两码/diagonal46.py",
            "五十二类与三轴/verified.json",
            "五十二类与三轴/anchors.py",
            "五十二类与三轴/catalogue.py",
            "最后一条保留轴/verified.json",
        ]
    ] + [BASE / p for p in ["centre.lrat.xz", "charts.txt"]]


def smoke():
    s = centre.exclude()
    need((len(s.ids), len(s.F)) == (9924, 46675), "formula size")
    return dict(
        formula=digest(s.byte()),
        profiles=routes.audit(),
        bills=routes.bounds(),
        census=len(centre.records()),
        controls=[digest(upper.export(i)) for i in (0, 1)],
    )


def full():
    print("CHECK 3552 charts on 636 orbits and the complete exclusion proof", flush=True)
    tab = shadow.clauses()
    proof = centre.proof(centre.exclude(), "centre")
    need(proof["steps"] == 92045, "step count")
    print(
        "CHECK 633 anchored charts, two independent propagators and all restricted completions",
        flush=True,
    )
    S = labelled.check_all()
    R = shadow.replay()
    need([w[0] for w in S["kept"]] == R["kept"], "chart discrepancy")
    print("CHECK both dense product controllers at every label and input", flush=True)
    T = [upper.replay(i) for i in (0, 1)]
    need(
        all(t["labels"] == 134056 and t["states"] == 21746944 and t["edges"] == 254713248 for t in T),
        "product counts",
    )
    return dict(charts=tab, proof=proof, propagation=S, independent=R, controllers=T)


if __name__ == "__main__":
    main()
