"""python3 run.py with GNU g++, Python 3.10+, POSIX. All calculations use fresh tables."""
import sys, subprocess as sp, shutil, tempfile, re, os
from pathlib import Path
if not __debug__: raise RuntimeError("assertions required")
base=Path(__file__).resolve().parent
def run(*args,log=None):
 print(*args,flush=True)
 out=sp.check_output(args,text=True)
 if log: Path(log).write_text(out)
 print(out,end='',flush=True)
 return out.split()
with tempfile.TemporaryDirectory() as tmp:
 for name in list(base.glob("*.py"))+list(base.glob("*.cpp"))+[base/"points.json"]:
  shutil.copy2(name, tmp)
 shutil.copy2(base/"coeff.json",tmp)
 os.mkdir(Path(tmp)/"riesz")
 shutil.copy2(base/"riesz/proof.py",Path(tmp)/"riesz")
 os.chdir(tmp)
 run("g++","--version")
 for name in ["halfturn","mirror","search7","bern"]:
  run("g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off","-fsanitize=undefined","-fno-sanitize-recover=undefined",name+".cpp","-o",name)
 for name in ["design","local7","hessian","fourth","series","splitting","triangles"]:
  run(sys.executable,name+".py")
 run("./halfturn","1000000","halfturn",log="halfturn.log")
 for k in ["2","3"]:run("./mirror",k,"1000000","mirror"+k,log="mirror"+k+".log")
 run(sys.executable,"witness.py")
 for k in range(6):
  w=run("./search7",str(k),"1000000")
  n,c,a,p=map(int,[w[3],w[5],w[7],w[9]])
  assert n+1==2*(c+a) and p==0 and a==int(k==5)
 run(sys.executable,"make.py")
 run("./bern")
 print("PASS")
