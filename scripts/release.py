"""Prepare an offline archive of a reviewed, clean source revision."""
from pathlib import Path, PurePosixPath
from urllib.parse import unquote
import hashlib, json, os, re, subprocess, sys, tempfile, zipfile
R=Path(__file__).resolve().parents[1]
def git(*args):
    return subprocess.check_output(['git',*args],cwd=R)
def need(test,msg):
    if not test:raise SystemExit(msg)
def validate(files):
    keys=set(files)
    for name,data in files.items():
        path=PurePosixPath(name)
        need(not path.is_absolute() and not set(path.parts)&{'.lake','.crowd-cache','.git','__pycache__','..','.local','logs'} and ':' not in name and '\\' not in name,'Unsafe archive name '+name)
        need(path.suffix.lower() not in ['.zip','.pyc','.exe','.dll','.olean','.ilean','.pem','.key'],'Unexpected artifact '+name)
        if not name.endswith('.md') or name.startswith('论文全文/'):continue
        for dest in re.findall(r'\]\(([^)]+)\)',data.decode('utf-8-sig')):
            if dest.startswith(('http:','https:','#','mailto:')): continue
            rel,_,fragment=dest.partition('#')
            loc=((R/name).parent/unquote(rel)).resolve().relative_to(R).as_posix()
            need(loc in keys or any(k.startswith(loc+'/') for k in keys),name+' -> '+dest)
            if re.fullmatch(r'L\d+',fragment):
                need(1<=int(fragment[1:])<=len(files[loc].splitlines()),name+' invalid line '+dest)
            if fragment and loc in ('formal/external/Tammes.md','formal/external/Sources.md'):
                need(('id="'+fragment+'"').encode() in files[loc],name+' invalid reference '+dest)

def main():
    need(not git('status','--porcelain'),'Commit or clean changes before archiving')
    for script in [['scripts/audit.py'],['scripts/community.py','--check'],['formal/review_check.py'],['formal/check_cards.py']]:
        subprocess.run([sys.executable,'-X','utf8','-B',*script],cwd=R,check=True)
    version=git('rev-parse','HEAD').decode().strip()
    files={}
    for entry in git('ls-files','-z').split(b'\0'):
        if entry:
            name=entry.decode('utf8')
            f=R/name
            need(f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(R),'File '+name)
            files[name]=f.read_bytes()
    validate(files)
    files['REVISION']=version.encode()+b'\n'
    files['SHA256SUMS']=''.join(hashlib.sha256(b).hexdigest()+'  '+name+'\n' for name,b in sorted(files.items())).encode()
    output=R.parent/('SphereLean-'+version[:12]+'.zip')
    with zipfile.ZipFile(output,'w',compression=zipfile.ZIP_DEFLATED) as z:
        for name,b in sorted(files.items()):
            zi=zipfile.ZipInfo(name);zi.create_system=3;zi.external_attr=0o100644<<16
            z.writestr(zi,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=7)
    with zipfile.ZipFile(output) as z,tempfile.TemporaryDirectory() as folder:
        need(set(z.namelist())==set(files),'Archive entry count changed')
        for line in z.read('SHA256SUMS').decode().splitlines():
            h,name=line.split('  ',1)
            need(hashlib.sha256(z.read(name)).hexdigest()==h,'Hash mismatch '+name)
        z.extractall(folder)
        for script in [['scripts/audit.py'],['scripts/community.py','--check'],['formal/check_cards.py'],['formal/check_m869.py'],['formal/external/check_tammes.py']]:
            subprocess.run([sys.executable,'-X','utf8','-B',*script],cwd=folder,check=True,stdout=subprocess.DEVNULL)
    print(output.name,len(files),'files',hashlib.sha256(output.read_bytes()).hexdigest())
if __name__=='__main__':main()
