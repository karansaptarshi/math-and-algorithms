"""Rebuild every included Lean file from a fresh temporary directory."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if len(sys.argv) != 2:
    raise SystemExit("Supply the path of a mathlib4 v4.36.0 checkout")
ml = Path(sys.argv[1]).resolve(strict=True)
here = Path(__file__).resolve().parent
def lake(*args):
    return subprocess.check_output(["lake", "env", *args], cwd=ml, text=True).strip()

compiler = lake("which", "lean")
libs = lake("printenv", "LEAN_PATH")
print(lake("lean", "--version"), flush=True)
modules = ("ReedSolomonMCA", "SmoothExamples", "OrbitCount", "OrbitSep", 
           "FieldFibers", "FixedCore", "Koala", "ExactInterval", "PowerMCA", "HalfRate",
           "InterleavedLists", "GoldList", "FoldSign", "FoldCount", "FoldGeometry",
           "FoldLift", "FoldConvert", "Mersenne","Pullback")
with TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=libs+os.pathsep+tmp)
    for mod in modules:
        print("Checking", mod, flush=True)
        source = mod + ".lean"
        shutil.copyfile(here / source, Path(tmp) / source)
        subprocess.run([compiler, "-DwarningAsError=true", "-o", mod+".olean", source],
                       cwd=tmp, env=env, check=True)
print("All nineteen Lean files compiled in a fresh directory.")
