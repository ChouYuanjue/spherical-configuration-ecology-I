"""Run simulated Git PRs in disposable repositories, without contacting a remote."""
from pathlib import Path
import subprocess,sys,shutil,tempfile,json
import check_submission as c
def run(path,*args,ok=True):
    r=subprocess.run(args,cwd=path,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    if (r.returncode==0)!=ok:raise RuntimeError(str(args)+'\n'+r.stdout)
    return r.stdout

def reject(f,*args):
    try:f(*args)
    except SystemExit:return
    raise AssertionError('Unexpected acceptance: '+str(args[0])[:48])

def main():
    db,_=c.parse()
    for path in ['formal/accept.py','formal/SphereTasks/Part4.lean','formal/SphereWork/M101/X.lean','formal/SphereProofs/M999.lean','formal/SphereProofs/M885.lean','.github/workflows/verify.yml','formal/SphereWork/M101/../Y.lean']:
        reject(c.group,[path],db,{})
    for body in ['theorem x : True := by sorry','axiom Bad : False','unsafe def x := 1','run_cmd pure ()','example : True := by native_decide']:
        reject(c.accept.validate_source,body,'sample')
    for log in ['','\'Z\' depends on axioms: [hidden]','\'Z\' does not depend on any axioms\n\'Z\' does not depend on any axioms']:
        reject(c.accept.audit,log,['Z'])
    print('Policy rejections passed. Running synthetic PRs.',flush=True)
    with tempfile.TemporaryDirectory(prefix='sphere-smoke-') as temp:
        base=Path(temp)/'base'
        candidate=Path(temp)/'submission'
        ignore=shutil.ignore_patterns('.git','.lake','.crowd-cache','__pycache__','logs','.local','*.zip')
        shutil.copytree(c.BASE,base,ignore=ignore)
        formal=base/'formal'
        def git(path,*args):return run(path,'git','-c','core.autocrlf=false','-c','user.name=LocalTest','-c','user.email=test@example.invalid',*args)
        def commit(path):
            git(path,'add','.')
            git(path,'commit','-qm','test')
        # Model a trusted, predeclared numerical subdomain. Never change the live registry.
        key='M869_Zero'
        proof='formal/SphereWork/M869/'+key+'.lean'
        spec={'task':'M869','region':'degree zero','coverage':'remaining degrees 1..255','type':'pairLegSum 0 = 64','proof':proof[7:]}
        (base/'registry/partitions.json').write_text(json.dumps({key:spec}),encoding='utf8')
        # Re-submit an actual conditional proof to a test-only baseline containing 17 examples.
        reg=base/'registry/accepted.json'
        seed=json.loads(reg.read_text(encoding='utf8'))
        seed.pop('M518')
        reg.write_text(json.dumps(seed,ensure_ascii=False),encoding='utf8')
        ordinary='formal/SphereProofs/M518.lean'
        (base/ordinary).unlink()
        run(formal,sys.executable,'-X','utf8','-B','make_tasks.py')
        git(base,'init','-q','-b','main')
        commit(base)
        git(base,'clone','-q',str(base),str(candidate))
        shutil.copyfile(c.BASE/ordinary,candidate/ordinary)
        target=candidate/proof
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_text('import SphereTasks.Part8C\nnamespace Sphere.Proofs\nopen Sphere.Tasks\ntheorem verifiedM869_Zero : pairLegSum 0 = 64 := by\n  norm_num [pairLegSum, vLegendre, Finset.sum_const]\nend Sphere.Proofs\n',encoding='utf8')
        commit(candidate)
        # Local dependency directory supplied separately. No olean from candidate.
        if sys.platform=='win32':
            # Windows file checkouts can use the project's existing dependency clones via a junction.
            run(formal,'powershell.exe','-NoProfile','-Command',"$null=New-Item -ItemType Junction -Path .lake -Target '"+str(c.F/'.lake').replace("'","''")+"'")
        else:(formal/'.lake').symlink_to(c.F/'.lake',target_is_directory=True)
        cmd=[sys.executable,'-X','utf8','-B','scripts/check_submission.py','--proposal',str(candidate)]
        try:
            print(run(base,*cmd),flush=True)
            r=json.loads((base/'logs/submission.json').read_text(encoding='utf8'))
            if not r['passed'] or r['tasks']!=['M518'] or r['parts']!=[key]:raise RuntimeError('Bad partition report')
            shutil.copyfile(base/'logs/submission.json',base/'logs/passed.json')
            (candidate/'formal/accept.py').write_text('raise SystemExit(0)\n')
            commit(candidate)
            failure=run(base,*cmd,ok=False)
            if 'Protected path:' not in failure:raise RuntimeError(failure)
            print('Protected checker edit rejected. Numerical partition accepted without closing parent.')
            # Exercise registration from the clean result. Keep the parent numerical task open.
            run(base,sys.executable,'-X','utf8','-B','scripts/community.py','--record','logs/passed.json','--pr','https://github.com/Example/Fixture/pull/1','--reviewer','test')
            accepted=json.loads(reg.read_text(encoding='utf8'))
            if 'M518' not in accepted or 'M869' in accepted:raise RuntimeError('Registration failed')
            print('M518 re-accepted from the PR report in the disposable registry.')
        finally:
            if sys.platform=='win32':(formal/'.lake').rmdir()
            else:(formal/'.lake').unlink()
if __name__=='__main__':main()
