"""Check exact scalar reductions and compiled enclosures. Run via cert/check.py mirror."""
from pathlib import Path
import tempfile, subprocess, sys
if not __debug__: raise RuntimeError("Keep assertions enabled")
root=Path(__file__).resolve().parent
def verify(cmd,log):
    actual=subprocess.check_output(cmd,cwd=root).decode('utf-8').splitlines()
    expected=(root/log).read_text('utf-8-sig').splitlines()
    if actual!=expected:
        raise RuntimeError("Output mismatch "+log+"\n"+"\n".join(actual[-6:]))
    print('PASS',log,flush=True)
if sys.argv[1:]==['python']:
    for s in ['design/heron','means/check','means/extra','four/bounds','angles/constants','seven/constants']:
        verify([sys.executable,'-B',s+'.py'],s+'.log')
elif sys.argv[1:]==['cpp']:
    cases=['design/cover','design/cover','seven/global','seven_a/main','seven_b/v','seven_c/iii','four/global','cube/check','order/compare','angles/narrow','stationary/check','regions/cover','regions/force','quadratic/check']
    with tempfile.TemporaryDirectory() as td:
        exe=str(Path(td)/'proof')
        for j,s in enumerate(cases):
            flags={1:['-DCHECK_NEAR']}.get(j,[])
            log={0:'design/proof',1:'design/near'}.get(j,s)
            print('Checking',log,flush=True)
            subprocess.run(['g++','-std=c++17','-O3','-ffp-contract=off','-fno-fast-math','-fopenmp',*flags,s+'.cpp','-o',exe],cwd=root,check=True)
            trees={0:'design/proof.tree',1:'design/near.tree',3:'seven_a/proof.tree',
                   6:'four/global.tree',9:'angles/narrow.tree',10:'stationary/check.tree',
                   11:'regions/cover.tree',12:'regions/force.tree'}
            args=[]
            if j in trees:
                args=['--replay' if j==3 else '--check',trees[j]]
                if j in [6,9,10,11,12]:log+='.check'
            verify([exe,*args],log+'.log')
else:raise SystemExit("argument must be python or cpp")
