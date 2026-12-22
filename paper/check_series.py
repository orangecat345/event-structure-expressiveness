"""Rebuild the research articles without changing tracked files."""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PAPERS = ("memory", "records", "spectrum", "contexts", "surplus", "wires", "attainment")


def check(directory, name, exact):
    for _ in range(2):
        result = run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                      "-output-directory=" + str(directory), name+".tex"],
                     cwd=HERE, stdout=PIPE, stderr=STDOUT)
        if result.returncode:
            raise RuntimeError(result.stdout.decode(errors="replace")[-1400:])
    log = (directory/(name+".log")).read_text(errors="replace")
    warnings = [line for line in log.splitlines()
                if any(s in line for s in ("Overfull", "Warning:", "Missing character:"))]
    if warnings:
        raise RuntimeError(warnings)
    current = (directory/(name+".pdf")).read_bytes()
    same = current == (HERE/(name+".pdf")).read_bytes()
    print(name, sha256(current).hexdigest(), "identical" if same else "different PDF bytes")
    if exact and not same:
        raise RuntimeError("Compare the compiler, fonts and PDF output for "+name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--exact", action="store_true",
                        help="require identical PDFs, including the typesetting environment")
    args = parser.parse_args()
    with TemporaryDirectory() as d:
        for name in PAPERS:
            check(Path(d), name, args.exact)
