"""Verify a submission from a trusted base checkout and a fresh module cache."""
from pathlib import Path
import argparse, shutil, hashlib, json, os, re, subprocess, sys, tempfile, time, datetime
BASE=Path(__file__).resolve().parents[1]
F=BASE/'formal'
sys.path.insert(0,str(F))
from make_tasks import check, read, parse, ACCEPTED, generate
import build_local, accept

def git(tree,*args):
    return subprocess.check_output(['git','-C',str(tree),*args])

def tree_files(tree):
    rows=git(tree,'ls-tree','-rz','HEAD').split(b'\0')
    return {path.decode('utf8'):meta.decode('ascii').split() for row in rows if row for meta,path in [row.split(b'\t',1)]}

def group(paths,db,registered):
    jobs={}
    check(paths,'No submitted proof files')
    for path in paths:
        m=re.fullmatch(r'formal/(?:SphereProofs/(M\d{3})|SphereWork/(M\d{3})/[A-Za-z]\w*(?:/[A-Za-z]\w*)*)\.lean',path,re.ASCII)
        check(m,'Protected path: '+path)
        k=m[1] or m[2]
        check(k in db and k not in ACCEPTED,'Unknown or already accepted: '+k)
        jobs.setdefault(k,[]).append(path)
    for k,files in jobs.items():
        if 'formal/'+db[k]['proof'] not in files:
            check(any(sh['task']==k and 'formal/'+sh['proof'] in files for sh in registered.values()),'No export or approved partition for '+k)
    return jobs

def stage(proposal,db,parts):
    base=tree_files(BASE)
    head=tree_files(proposal)
    check(not (base.keys()-head.keys()),'File deletions require separate maintenance review')
    changed=[f for f in head if head[f]!=base.get(f)]
    jobs=group(changed,db,parts)
    for path in changed:
        mode,kind,oid=head[path]
        check(mode=='100644' and kind=='blob','Expected plain non-executable source')
        target=BASE/path
        check(not target.exists() and not target.is_symlink(),'Existing file edits require separate maintenance review: '+path)
        check(target.resolve().is_relative_to(F.resolve()),'Invalid path')
        data=git(proposal,'cat-file','blob',oid)
        data.decode('utf8')
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
    return jobs

def verify_part(key,sh,env):
    k=sh['task']
    check(re.fullmatch(k+r'_[A-Za-z]\w*',key) and sh['region'] and sh['coverage'],'Invalid partition metadata')
    mod='SphereWork.'+k+'.'+key
    check(sh['proof']==mod.replace('.','/')+'.lean','Wrong partition file')
    accept.inspect_proof({'id':k,'proof':sh['proof']},key)
    build_local.compile_modules([mod],env)
    name='Sphere.Proofs.verified'+key
    accept.run('import '+mod+'\nopen Sphere.Tasks\nexample : '+sh['type']+' := @'+name+'\n#print axioms '+name+'\n',env,[name])

def dependencies(mods):
    paths=set()
    def visit(mod):
        if mod in paths:return
        paths.add(mod)
        for name in re.findall(r'(?m)^import (Sphere(?:Work|Proofs)\.[\w.]+)',read(F/(mod.replace('.','/')+'.lean'))):
            visit(name)
    for mod in mods:visit(mod)
    return {'formal/'+m.replace('.','/')+'.lean' for m in paths}

def install_cache(required):
    build_local.REQUIRED=set()
    for f in required:
        check(re.fullmatch(r'formal/(?:SphereWork|SphereProofs)/[\w/]+\.lean',f),'Invalid cache entry')
        stem=f[7:-5]
        build_local.REQUIRED.add(stem.replace('/','.'))
        for ext in ('.olean','.sha256'):
            target=build_local.CACHE/(stem+ext)
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(BASE/'logs/reuse'/(stem+ext),target)


def export_modules(files):
    name='lean-modules-'+os.environ['GITHUB_RUN_ID']+'-'+os.environ['GITHUB_RUN_ATTEMPT']
    modules={}
    for f in sorted(files):
        stem=f[7:-5]
        modules[f]={}
        for ext in ('.olean','.sha256'):
            rel=stem+ext
            target=BASE/'logs/modules'/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(build_local.CACHE/rel,target)
            with target.open('rb') as stream:
                h=hashlib.sha256()
                for block in iter(lambda:stream.read(1024*1024),b''):
                    h.update(block)
                modules[f][ext]=h.hexdigest()
    return dict(name=name,modules=modules)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--proposal',type=Path,help='CI only. Fresh base checkout and separate candidate checkout')
    mode.add_argument('--ids',nargs='+')
    mode.add_argument('--parts',nargs='+')
    mode.add_argument('--regress',action='store_true')
    ap.add_argument('--report',type=Path,default=BASE/'logs/submission.json')
    ap.add_argument('--incremental',action='store_true',help='Only for local development')
    ap.add_argument('--reuse-reviewed',action='store_true')
    ap.add_argument('--export-modules',action='store_true')
    a=ap.parse_args()
    check(not (a.incremental and (a.export_modules or a.reuse_reviewed)), 'Cannot archive incremental checks')
    check(not(a.proposal and a.incremental),'Fresh cache required')
    started=time.monotonic()
    rec=dict(started=datetime.datetime.now(datetime.timezone.utc).isoformat(),passed=False,incremental=a.incremental)
    try:
        db=generate(verify=True)
        parts=json.loads(read(BASE/'registry/partitions.json'))
        rec.update(interface=json.loads(read(F/'tasks.json'))['version'],toolchain=read(F/'lean-toolchain').strip(),sha256={})
        if a.proposal:
            rec.update(base=git(BASE,'rev-parse','HEAD').decode().strip(),candidate=git(a.proposal,'rev-parse','HEAD').decode().strip())
            jobs=stage(a.proposal,db,parts)
            ids=[k for k in jobs if 'formal/'+db[k]['proof'] in jobs[k]]
            partial=[key for key,sh in parts.items() if 'formal/'+sh['proof'] in jobs.get(sh['task'],[])]
        else:
            ids=sorted(k for k,t in db.items() if (F/t['proof']).is_file()) if a.regress else (a.ids or [])
            partial=a.parts or []
            jobs={}
        check(all(k in db for k in ids) and all(k in parts for k in partial),'Unknown task or partition')
        check(len(set(ids))==len(ids) and len(set(partial))==len(partial),'Duplicate request')
        selected = set(ids) | {parts[x]['task'] for x in partial}
        heavy = sorted(k for k in selected if '证书' in db[k]['tag'])
        if heavy:
            os.environ['SPHERE_JOBS'] = '1'
        print('Lean workers:', os.getenv('SPHERE_JOBS', '2'), 'heavy:', heavy, flush=True)
        rec.update(tasks=ids,parts=partial)
        if a.proposal:rec['head']=os.getenv('PR_HEAD_SHA') or rec['candidate']
        files=dependencies(['SphereProofs.'+k for k in ids]+['SphereWork.'+parts[x]['task']+'.'+x for x in partial])
        for path in (f for paths in jobs.values() for f in paths):
            check(path in files,'Unused helper: '+path)
        for path in sorted(files):rec['sha256'][path]=hashlib.sha256((BASE/path).read_bytes()).hexdigest()
        if a.proposal:
            # Only fixed mathlib modules may be fetched. Never use the candidate's Lake files.
            extra=set()
            for path in files:
                extra.update(re.findall(r'(?m)^import (Mathlib(?:\.[A-Za-z0-9_]+)*)\s*$',read(BASE/path)))
            lib=F/'.lake/packages/mathlib/.lake/build/lib/lean'
            missing=sorted(m for m in extra if not (lib/(m.replace('.','/')+'.olean')).exists())
            if missing:subprocess.run([sys.executable,'-X','utf8','-B','bootstrap.py','--extra',*missing],cwd=F,check=True)
        with tempfile.TemporaryDirectory(prefix='sphere-gate-') as tmp:
            if not a.incremental:build_local.CACHE=Path(tmp)
            if a.reuse_reviewed:
                required=json.loads(read(BASE/'logs/required.json'))
                check(a.proposal and set(required)==files-{f for paths in jobs.values() for f in paths},
                      'Only reviewed imports may be restored')
                install_cache(required)
            env=build_local.environment()
            for x in partial:verify_part(x,parts[x],env)
            if ids:accept.batch(db,ids,env)
            if a.regress:accept.contracts(db,env)
            if a.export_modules:rec['archive']=export_modules(files)
        rec.update(passed=True,axiomAllowlist=sorted(accept.ALLOW))
    finally:
        rec['elapsedSeconds']=round(time.monotonic()-started,2)
        if sys.platform.startswith('linux'):
            import resource
            rec['maxChildKiB']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        a.report.parent.mkdir(parents=True,exist_ok=True)
        a.report.write_text(json.dumps(rec,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
        print('Report',a.report)
if __name__=='__main__':main()
