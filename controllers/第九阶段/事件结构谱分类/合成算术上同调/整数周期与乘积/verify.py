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


from period import analyze, at, need, masks
from ring import family, chain, test_schedule
from census import survey, six, products, square, replay, MI, MJ, parse, pairs
from physical import coupled, common, audit


def record():
    files = set(BASE.glob("*.py")) | set(modules().values())
    files.update(MI / f for f in ["derivation.py", "six_vertices.py", "verified.json"])
    files.update(
        MJ / f
        for f in [
            "layered.py",
            "cost.py",
            "program.py",
            "prime.py",
            "diamonds.py",
            "pure.py",
            "audit.py",
            "pcontroller.py",
            "verified.json",
        ]
    )
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in files}


def reject():
    def fails(fn, kind):
        try:
            fn()
        except kind:
            return True
        raise AssertionError("invalid case accepted")

    X = analyze([7, 11, 13, 14])
    need(X["sufficient_from"] > 1, "early case changed")
    F = chain(2)[1]
    return [
        fails(lambda: analyze([1, 4]), ValueError),
        fails(lambda: analyze([3, 5, 6], limit=1), RuntimeError),
        fails(lambda: analyze(F, hints={1: {F[0]: 3}}), AssertionError),
        fails(lambda: at(X, 1), ValueError),
        fails(lambda: at({**X, "offsets": ["1"] * 3}, 6), AssertionError),
        fails(lambda: analyze([]), ValueError),
    ]


def smoke():
    examples = [
        (3, 6),
        (3, 6, 12, 24, 17),
        chain(2)[1],
        masks(pairs + parse("012 013 235 234 145 024 134 125 035 045")),
    ]
    L = [analyze(F) for F in examples]
    need([A["period"] for A in L] == [1, 2, 2, 1] and L[-1]["seed"][0] > 1, "period examples")
    for A in L:
        replay(A)
    values = [test_schedule(3, b) for b in range(1, 7)]
    need(values == [3, 5, 6, 9, 11, 12], "three")
    return dict(small=L, three=values, negative=reject())


def full():
    print("EXACT all finite tasks through five names and marked six-name classes", flush=True)
    S = survey()
    T = six()
    need(
        T["groups"] == [[1, (1, 0, 0, 0), 2112], [2, (1, 0, 1, 0), 12140], [3, (1, 1, 0, 1), 30]],
        "classification",
    )
    P = products()
    W = square()
    print("CHAIN schedules, obstructions and 358536 shorter lists", flush=True)
    F = family()
    need(F["lists"] == 358536, "enumeration")
    print("PHYSICAL paired machines and signed phase flip", flush=True)
    C = common()
    E = coupled(False)
    print("PRIME histories, both sides from reset, graph re-exports", flush=True)
    D = coupled(True)
    J = [audit(command("physical.py", "--table", *mode)) for mode in (["--relaxed"], [])]
    need([u["codes"] for u in J] == [32, 33], "price export")
    need(len(C["changed"]) == 64 and len(E["changed"]) == 1 and len(D["changed"]) == 6, "moves")
    need(
        [[x["codes"] for x in m["runs"]] for m in C["models"]]
        == [[65, 128, 193, 256, 321, 384], [65, 129, 192, 257, 321, 384]],
        "phase",
    )
    return dict(survey=S, six=T, products=P, square=W, chain=F, shared=C, cyclic=E, prime=D, exports=J)


if __name__ == "__main__":
    main()
