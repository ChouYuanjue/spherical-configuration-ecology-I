"""Check small independent Lean lemmas. Does not call a numerical solver."""
from pathlib import Path
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
env = os.environ.copy()
if len(sys.argv) > 2:
    raise SystemExit("usage: python check_lean.py [PATH_TO_LAKE_PACKAGES]")
if len(sys.argv) == 2:
    packages = Path(sys.argv[1]).resolve()
    dirs = sorted(packages.glob("*/.lake/build/lib/lean"))
    if packages / "mathlib/.lake/build/lib/lean" not in dirs:
        raise SystemExit("No built Mathlib in the specified packages directory")
    env["LEAN_PATH"] = os.pathsep.join(map(str, dirs))

def call(*args):
    out = subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    text = out.stdout.decode("utf-8", errors="replace")
    if out.returncode:
        print(text)
        raise SystemExit(out.returncode)
    return text.strip()

ver = call("lean", "--version")
print(ver, flush=True)
if "version 4.35.0" not in ver:
    raise SystemExit("These sources and logs use Lean 4.35.0")
for name in ["ScalarChecks", "DesignReduction", "VerifiedSeven",
             "MomentBounds", "TreeSoundness","PairedMoments","CutBound","Plane"]:
    actual = call("lean", name + ".lean")
    expected = (root / (name + ".log")).read_text(encoding="utf-8-sig").strip()
    if actual.splitlines() != expected.splitlines():
        print(actual)
        raise SystemExit("Unexpected diagnostics for " + name)
    print("PASS", name, len(actual.splitlines()), flush=True)
print("ALL LEAN CHECKS PASSED")
