"""Execute in a temporary copy. POSIX with g++ or Windows with Ubuntu/WSL and g++."""
from pathlib import Path
import os,sys,subprocess as sp,shutil,tempfile,hashlib
if not __debug__ or os.getenv('PYTHONOPTIMIZE'):raise RuntimeError('Keep assertions enabled')
win=sys.platform=='win32'
here=Path(__file__).resolve().parent
def run(*args,linux=False):
    cmd=(['wsl.exe','--exec'] if linux and win else [])+list(args)
    print('\n--',Path.cwd().name,*[Path(a).name if a==sys.executable else a for a in cmd],flush=True)
    sp.run(cmd,check=True)
def py(*names):
    for name in names:run(sys.executable,'-B',name+'.py')
def cpp(name,*args):
    run('g++','-std=c++17','-O2','-fsanitize=undefined','-fno-sanitize-recover=all',name+'.cpp','-o',name,linux=True)
    run('./'+name,*args,linux=True)
def check(folder):
    print('\n===',folder,flush=True)
    if folder=='mirror':
        run(sys.executable,'-B','verify.py','python')
        run('python3','-B','verify.py','cpp',linux=True)
    elif folder=='seven':
        for line in Path('riesz/SHA256SUMS').read_text().splitlines():
            h,f=line.split()
            assert hashlib.sha256((Path('riesz')/f).read_bytes()).hexdigest()==h
        py('riesz/proof')
        run('python3','run.py',linux=True)
    elif folder=='near':py('near')
    elif folder=='design':py('weak8','eight_point_3design_conic_certificate','check_balanced44','cube45','check45','eight_SAP_odd_modes_certificate')
    elif folder=='exclude':
        py('profile','latitudes','force','convexity','packing')
        cpp('antipode')
        cpp('mirror')
    elif folder=='restrictions':
        py('verify_cs7','verify_cs8_2','check47','replay48','multiplicity49')
        cpp('adaptive49','200000','40')
    elif folder=='extra':
        py('design8','rigid39','stress_graph39','pencil39','rigidity_double40','verify_triples40','twopoint40','face42','jets42','verify43')
    else:raise ValueError(folder)
if __name__=='__main__':
    old=Path.cwd()
    dirs=['design','exclude','near','seven','restrictions','extra','mirror']
    for d in sys.argv[1:] or dirs:
        assert d in dirs
        with tempfile.TemporaryDirectory() as tmp:
            try:
                os.chdir(shutil.copytree(here/d,Path(tmp)/d))
                check(d)
            finally:os.chdir(old)
        print('OK',d,flush=True)
    print('ALL REQUESTED CHECKS PASSED')
