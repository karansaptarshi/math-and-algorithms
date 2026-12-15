"""Run the finite checks. Optionally rebuild the Lean developments."""
import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
RATE = ROOT / "coding-theory/rate-16"
CASES = ROOT / "coding-theory/counterexamples"
PURE = ROOT / "pure-s/verification"


def compare(directory, program, log=None):
    source = directory / program
    expected = directory / log if log else source.with_suffix(".log")
    result = subprocess.run([sys.executable, "-B", program], cwd=directory,
                            stdout=subprocess.PIPE, text=True, check=True)
    before, after = expected.read_text().splitlines(), result.stdout.splitlines()
    if before != after:
        diff = difflib.unified_diff(before, after, str(expected.name), program, lineterm="")
        raise SystemExit("\n".join(diff)[:1200])
    print(f"Matched {source.relative_to(ROOT)}", flush=True)


def integrity():
    for folder in (CASES, RATE, ROOT / "hankel", ROOT / "binary32", ROOT / "collatz-game"):
        for line in (folder / "SHA256SUMS").read_text().splitlines():
            expected, name = line.split(maxsplit=1)
            if hashlib.sha256((folder / name).read_bytes()).hexdigest() != expected:
                raise SystemExit(f"Checksum mismatch in {folder.name}/{name}")
    print("Matched all five package checksum lists.", flush=True)


def finite():
    for name, log in (("check_koala", "arithmetic"), ("check_mersenne", "mersenne"),
                      ("check_gold", "gold"), ("compare", "compare")):
        compare(CASES, name + ".py", log + ".log")
    for name in ("Constants", "proof/Example", "proof/Boundary", "alternatives/check",
                 "alternatives/four/Check", "blocks/Verify", "blocks/Compare"):
        compare(RATE, name + ".py")
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        proof = ROOT / "hankel/proof_check.py"
        shutil.copyfile(proof, folder / proof.name)
        subprocess.run([sys.executable, "-B", proof.name], cwd=folder, check=True)
        if json.loads((folder / "proof-check.json").read_text()) != json.loads(
                (proof.parent / "proof-check.json").read_text()):
            raise SystemExit("Hankel certificate mismatch")
    compare(ROOT / "hankel", "crosscheck.py")
    subprocess.run([sys.executable, "-B", ROOT / "square-packing/check.py"], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", action="store_true", help="Replay the four pure S simulations")
    parser.add_argument("--lean", type=Path, metavar="MATHLIB", help="Path to a built mathlib 4.36.0 checkout")
    args = parser.parse_args()
    integrity()
    finite()
    if args.examples:
        for name, log in (("tests", "checks"), ("chronicle", "chronicle"),
                          ("split", "split"), ("test_cut", "tests")):
            compare(PURE / "Examples", name + ".py", log + ".log")
    if args.lean:
        ml = args.lean.resolve(strict=True)
        with tempfile.TemporaryDirectory() as tmp:
            env = dict(os.environ, TMPDIR=tmp)
            subprocess.run(["bash", PURE / "Lean/check.sh"], env=env, check=True)
            subprocess.run([sys.executable, "-B", CASES / "replay.py", ml], env=env, check=True)
            subprocess.run(["lake", "env", "bash", RATE / "proof/replay.sh"], cwd=ml, env=env, check=True)
    print("All selected checks passed.")


if __name__ == "__main__":
    main()
