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


from capacity import need, exhaustive, samples, family, optimal, sqrt_cost
from inventory import compare, grid64
from names import examples, power_case, literal_test


def extra():
    root = BASE.parent / "任意阶障碍"
    return [
        root / f
        for f in [
            "grid.py",
            "prime_task.py",
            "proofcheck.py",
            "symbolic.py",
            "compare.py",
            "verified.json",
        ]
    ]


def smoke():
    p, q, t = family(2, 2, 3)
    Z = optimal(p, q, 2, True)
    need(t == 6 and Z["tags"] == 6, "9/5")
    a = power_case(1, False, True)
    need(a["vertices"] == 65 and a["maximal_faces"] == 241, "first table")
    need(command("capacity.py", "--sqrt", "--copies", "100")["tags"] == 7, "CLI")
    need(len(command("names.py", "--names")["map"]) == 65, "names CLI")
    return dict(first=a, price=Z, literal=literal_test(), sqrt=[sqrt_cost(n) for n in range(1, 11)])


def full():
    print("TINY ASSIGNMENTS AND ALL DUAL VERTICES", flush=True)
    E = exhaustive()
    need(E == dict(prices=4802, compared=14406), "scope")
    print("POWERS, NAMED MAPS AND NUMERICAL CASES", flush=True)
    W = examples()
    need(
        W["powers"][1]["maximal_faces"] == 58200 and W["powers"][2]["vertices"] == 274625,
        "larger powers",
    )
    S = samples()
    need(S["sqrt"][-2:] == [(9999, 68), (10000, 59)], "lattice")
    print("CONTROLLERS AT 9 AND 16 NAMES", flush=True)
    T = [compare(3, 2, 5, True), compare(4, 2, 8, False)]
    need([D["symbolic"]["changed_slots"] for D in T] == [96, 320], "same shell")
    print("64 NAMES AND 41664 SWITCHES, SYMBOLIC", flush=True)
    U = grid64()
    need(U["triples"] == [33024, 35840] and U["toggled"] == 8704, "switch count")
    return dict(tiny=E, names=W, examples=S, controllers=T, symbolic_64=U)


if __name__ == "__main__":
    main()
