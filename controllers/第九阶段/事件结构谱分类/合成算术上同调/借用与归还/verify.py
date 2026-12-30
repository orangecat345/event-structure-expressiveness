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
                for base in (BASE, BASE.parent / "方向数与渐近谱")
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


from derivation import need, cases, audit, simple
from minimum import matching, verify_tiny
from size import optimum, replay
from six_vertices import simplex_check, enumerate_six
from support import second
from circuits import replay as circuit_check
from exchange import laws, experiment
from twin import pair
from polynomials import catalog, sign_test, finite, prices


def record():
    files = set(BASE.glob("*.py")) | set(modules().values())
    for folder, names in [
        ("方向数与渐近谱", "realization.py capacity.py names.py verified.json"),
        ("任意阶障碍", "grid.py prime_task.py proofcheck.py symbolic.py compare.py verified.json"),
    ]:
        files.update(BASE.parent / folder / name for name in names.split())
    return {p.relative_to(ROOT).as_posix(): digest(p) for p in files}


def smoke():
    small = command("catalyst.py", "--h", "3/2", "--rank", "2", "--P", "0", "2", "--Q", "3")
    need(small["reason"] == "derivative" and small["asymptotic"] and not small["catalytic"], "endpoint")
    plan = command("catalyst.py", "--P", "1", "0", "2", "--Q", "0", "2", "0", "1", "--plan")
    need(
        plan["reason"] == "at_one" and plan["first_binomial"]["n"] == 1 and plan["allocation"],
        "allocation",
    )
    M = [matching(n) for n in range(1, 11)]
    need([i + 1 for i, z in enumerate(M) if z] == [1, 3], "powers")
    E = optimum(6)
    need(E["alpha"] == 38 and E["steps"] == [2] and E["degree"] == 7, "size")
    return dict(
        topology=simplex_check(),
        two=cases(),
        example=laws(),
        sizes=E,
        failures=M,
        input_fractional=small,
        input_plan=plan,
    )


def full():
    print("TEST roots, allocation and all signed cubics", flush=True)
    cat = catalog()
    sign = sign_test()
    cubics = finite()
    pos = prices()
    need(sign == dict(axis=2048, interval=4096), "roots")
    need(
        cubics
        == dict(
            tested=13122,
            classes={"separated": 7896, "direct": 4837, "only limit": 129, "borrow": 260},
            max_binomial=150,
            rejections=32100,
        ),
        "signed cubics",
    )
    print("AUDIT optimal partitions with zero-weight vertices", flush=True)
    J = simple(3, 2)
    F = (3, 6)
    slices = [audit(a, b) for a, b in [(J, J), (F, F), (F, J), (J, simple(2, 1))]]
    need(
        [z["partitions"] for z in slices] == [21147] * 3 + [203]
        and any(s["zero_mass_entries"] for s in slices),
        "partitions",
    )
    print("ENUMERATE six names, incidence, nonnegative supports and integer rows", flush=True)
    H = enumerate_six()
    need(
        (H["checked"], H["classes"], H["examples"], H["orbits"]) == (59049, 194, 14282, 46), "six names"
    )
    S = second(H["records"])
    T = circuit_check(H["records"], S["table"])
    need(S["transition"] == [(1, 1, 2112), (1, 2, 7740), (2, 2, 4400), (3, 3, 30)], "order counts")
    print("CHECK smallest auxiliaries and minimal distributions", flush=True)
    small = verify_tiny()
    need(small["objects"] == {1: 1, 2: 2, 3: 9, 4: 114, 5: 6894}, "objects")
    p = replay()
    print("BUILD event structures and test every principal subset on six names", flush=True)
    e = experiment()
    need(e["first"]["colors"] == 4 and e["second"]["colors"] == 3, "six ranks")
    print("BUILD both event structures on 24 names", flush=True)
    v = pair()
    need(v["first"]["codes"] == 1329 and v["first"]["points"] == 191006, "large system")
    return dict(
        catalog=cat,
        sign=sign,
        cubics=cubics,
        prices=pos,
        partitions=slices,
        six=H,
        usable=S,
        circuits=T,
        minima=small,
        sizes=p,
        events=e,
        paired=v,
    )


if __name__ == "__main__":
    main()
