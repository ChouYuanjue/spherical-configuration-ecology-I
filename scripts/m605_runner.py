"""Use the normal M605 gate with signature-checked dependencies from this run."""
from pathlib import Path
import json, os, shutil, sys
import check_submission as gate
from check_submission import build_local as b, accept
from make_tasks import generate

prefix = 'SphereWork.M605.'
proof = 'SphereProofs.M605'
part = os.environ['PART']
proposal = Path('../proposal')
db = generate(verify=True)
target = Path('logs/parts')
work = Path('formal/SphereWork/M605')
base = ['Base','PolyOps','Stripe']
big = ['SA0','SB0'] + ['SG'+str(i) for i in range(7)]
base += [k+'Data' for k in big]
groups = {'shared': base, 'Min':['Min'], 'A':['SA1','SA2','SA3','SA4'],
          'B':['SB1','SB2','SB3','SB4'], 'SG7':['SG7']}
for k in big:
    files = sorted(f.stem for f in (proposal/work).glob(k+'Block*.lean'))
    assert files
    if k == 'SG0':
        for j in range(3):
            groups[k+str(j)] = files[j::3]+([k+'Meta'] if j==0 else [])
    else:
        groups[k] = files+[k+'Meta',k]

def restore():
    if part == "shared":
        return
    for group, modules in groups.items():
        if group != 'shared' and part != 'final':
            continue
        root = target/group
        for m in modules:
            assert (root/'SphereWork/M605'/(m+'.olean')).is_file(), m
        for src in root.rglob('*.olean'):
            rel = src.relative_to(root)
            b.REQUIRED.add('.'.join(rel.with_suffix('').parts))
            for ext in ['.olean','.sha256']:
                dest = (b.CACHE/rel).with_suffix(ext)
                dest.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(src.with_suffix(ext),dest)
    if part == 'final':
        b.REQUIRED.update(prefix+f.stem for f in work.glob('*.lean')
                          if f.stem not in ['Main','SG0'])

if part == 'final':
    original = b.compile_modules
    def checked(*args, **kwargs):
        restore()
        return original(*args, **kwargs)
    accept.compile_modules = checked
    sys.argv = ['check_submission.py','--proposal',str(proposal),'--export-modules']
    gate.main()
else:
    jobs = gate.stage(proposal,db,json.loads(Path('registry/partitions.json').read_bytes()))
    assert set(jobs)=={'M605'}
    accept.inspect_proof(db['M605'])
    restore()
    expected = set(b.REQUIRED)
    mods = [prefix+m for m in groups[part]]
    b.compile_modules(mods)
    for path in gate.dependencies(mods):
        mod = path[7:-5].replace('/','.')
        if mod in expected:
            continue
        for ext in ['.olean','.sha256']:
            rel = Path(path[7:]).with_suffix(ext)
            dest = target/part/rel
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(b.CACHE/rel,dest)
