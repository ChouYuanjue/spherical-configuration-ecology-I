"""Prepare an isolated locked Lake workspace. Never run lake update."""
from pathlib import Path
import argparse, subprocess, hashlib, json, re, sys, os
from build_local import HERE, manifest, environment
from make_tasks import check

def run(*args, root=HERE):
    subprocess.run(args,cwd=root,check=True)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--check',action='store_true',help='Offline, verify local dependencies only')
    cli.add_argument('--all',action='store_true',help='Request full mathlib cache')
    cli.add_argument('--extra',nargs='+',default=[],help='Additional mathlib imports to fetch')
    args=cli.parse_args()
    lock=HERE/'lake-manifest.json'
    before=lock.read_bytes()
    for pkg in manifest['packages']:
        name=pkg['name']
        dest=HERE/'.lake/packages'/name
        if not dest.exists() and not args.check:
            print('Installing',name,pkg['rev'],flush=True)
            dest.parent.mkdir(parents=True,exist_ok=True)
            run('git','init','-q',str(dest))
            run('git','config','core.autocrlf','false',root=dest)
            run('git','remote','add','origin',pkg['url'],root=dest)
        check((dest/'.git').is_dir(),'Missing dependency '+name)
        revision=subprocess.run(['git','rev-parse','--verify','HEAD'],cwd=dest,capture_output=True,text=True)
        if revision.returncode and not args.check:
            run('git','fetch','--depth=1','origin',pkg['rev'],root=dest)
            run('git','checkout','-q','--detach',pkg['rev'],root=dest)
        run('git','diff','--quiet','HEAD','--',root=dest)
    environment()
    files=list(HERE.glob('Sphere*.lean'))
    for group in ['SphereChecks','SphereProofs','SphereTasks','SphereWork','external']:
        files+=list((HERE/group).rglob('*.lean'))
    files+=list((HERE.parent/'论文全文/cert/lean').glob('*.lean'))
    modules=sorted({mod for f in files for mod in re.findall(r'(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+(Mathlib[\w.]*)',f.read_text(encoding='utf-8-sig'))}|set(args.extra))
    check(all(re.fullmatch(r'Mathlib(?:\.[A-Za-z0-9_]+)*',m) for m in modules),'Invalid mathlib import')
    if not args.check:
        run('lake','exe','cache','get',*(() if args.all else modules))
        check(before==lock.read_bytes(),'Manifest changed')
        environment()
    lib=HERE/'.lake/packages/mathlib/.lake/build/lib/lean'
    missing=[m for m in modules if not (lib/(m.replace('.','/')+'.olean')).is_file()]
    check(not missing,'Missing cache for '+str(missing[:12]))
    print('Locked dependencies:',len(manifest['packages']),'direct mathlib imports:',len(modules),'manifest SHA256',hashlib.sha256(before).hexdigest())
if __name__=='__main__': main()
