"""Read fixed mathematical statements, build the dependency graph and Lean checks."""
from pathlib import Path
import argparse, collections, hashlib, json, re, sys

ROOT = Path(__file__).resolve().parent
S = ROOT/'SphereTasks'
SOURCES = sorted(S.glob('Part*.lean')) + [S/'Finals.lean']
RECORDS=json.loads((ROOT.parent/'registry/accepted.json').read_text(encoding='utf-8'))
BUILT={k for k,v in RECORDS.items() if v['scope']=='baseline'}
ACCEPTED=set(RECORDS)
TOP = ['M901','M902','M903','M904']
TARGET = 'Theorem11 ∧ Theorem12 ∧ Theorem13 ∧ dimH R8nontrivial = 7'
def check(ok, message):
    if not ok: raise SystemExit(message)
def read(p): return p.read_text(encoding='utf-8-sig')
def digest(s): return hashlib.sha256(s.encode('utf8')).hexdigest()
def put(rel, text, verify=False):
    path=ROOT/rel
    text=text.rstrip()+'\n'
    if path.exists() and read(path)==text: return
    check(not verify, 'Out of date: '+str(rel))
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('w',encoding='utf8',newline='\n') as f: f.write(text)
def parse():
    # Add reviewed prerequisites without changing the shared Lean definitions.
    added=json.loads(read(ROOT.parent/'audit/added-inputs.json'))
    db={}
    for file in SOURCES:
        t=read(file)
        matches=list(re.finditer(r'^-- TASK (.*)\n(def (M[1-9]\d\d) : Prop :=[\s\S]*?)(?=\n\n|\Z)', t, re.M))
        ids=re.findall(r'^def (M\d+) ', t, re.M)
        check(ids==[m[3] for m in matches] and len(ids)==t.count('-- TASK '),'Mismatch: '+file.name)
        for m in matches:
            k,title,where,pred,kind,note=map(str.strip,m[1].split('|'))
            deps=[] if pred=='-' else pred.split(',')
            # Preserve the order of every existing binder, including earlier additions.
            extra=[x for x in added.get(k,[]) if x not in deps]
            if extra:
                deps=sorted(deps+extra) if deps==sorted(deps) else extra+deps
            check(k==m[3] and k not in db and len(set(deps))==len(deps), 'ID or repeated input: '+k)
            check(kind in ('普通','大数值','组合'), 'Bad tag '+k)
            check(not re.search(r'\bM\d{3}\b',m[2][8:]),'Nested task ID '+k)
            db[k]=dict(id=k,title=title,part=int(k[1]),location=where,inputs=deps,
                tag='Lean 大数值证书' if kind=='大数值' else kind,guide=note,
                module='SphereTasks.'+file.stem,line=t.count('\n',0,m.start(2))+1,
                result=m[2],users=[],provided=k in BUILT,proof='SphereProofs/'+k+'.lean',
                name='Sphere.Proofs.verified'+k,gate='SphereChecks/'+k+'.lean',
                type=' → '.join(deps+[k]))
    order=[]
    def visit(k,path):
        check(k in db,'Unresolved input '+str(path+[k]))
        check(k not in path,'Cycle '+str(path+[k]))
        if k in order: return
        item=db[k]
        for i in item['inputs']:
            visit(i,path+[k])
            db[i]['users'].append(k)
        item['height']=max((db[i]['height']+1 for i in item['inputs']),default=0)
        item['imports']=sorted(set(db[i]['module'] for i in [k,*item['inputs']]))
        if k in ('M576','M581'):
            item['imports'].append('SphereTasks.CubeDeficit')
        order.append(k)
    for k in TOP: visit(k,[])
    core=set(order)
    for k in db: visit(k,[])
    for k,item in db.items():
        item['main']=k in core
        item['users'].sort()
    check(ACCEPTED<=set(db),'Unknown acceptance record')
    for k,r in RECORDS.items():
        check((ROOT/db[k]['proof']).is_file() and r.get('evidence') and r.get('scope') in ('baseline','merged'), 'Invalid record '+k)
        db[k]['accepted']=True
    return db, order

def strict_gate(item):
    """Confirm the declaration kind, explicit domains and nominal conclusion."""
    q=item['name']
    chain=''.join('    let .forallE _ d t .default := t | throwError "expected explicit binder '+x+'"\n    unless d.isConstOf `Sphere.Tasks.'+x+' do throwError "wrong parameter '+x+'"\n' for x in item['inputs'])
    return (f'run_cmd do\n'
        f'    let some (.thmInfo decl) := (← Lean.getEnv).find? `{q} | throwError "not a theorem {q}"\n'
        f'    let t := decl.type\n'+chain+
        '    unless t.isConstOf `Sphere.Tasks.'+item['id']+' do throwError "wrong final target '+item['id']+'"\n')

def gate(item):
    code='import Lean\n'+''.join('import '+s+'\n' for s in item['imports'])
    return code+'import SphereProofs.'+item['id']+'\n\nopen Sphere.Tasks\n\nexample : '+item['type']+' := @'+item['name']+'\n#print axioms '+item['name']+'\n'+strict_gate(item)

def names(db,core):
    return [k for k,i in db.items() if i['main']==core and not i['provided']]

def compose(db,order):
    closed=set()
    for k in order:
        if k in BUILT and set(db[k]['inputs'])<=closed:
            closed.add(k)
    lines=['import SphereTasks.'+p.stem for p in SOURCES]+['import SphereProofs.'+k for k in sorted(BUILT)]
    lines.append('import SphereTasks.CubeDeficit')
    lines+=['','namespace Sphere.Tasks','open MeasureTheory','','set_option maxHeartbeats 4000000','set_option maxRecDepth 4096','']
    for k,i in db.items():
        lines.append("abbrev Goal"+k+" : Prop := "+i['type'])
        if i['provided']: lines.append('example : Goal'+k+' := @'+i['name'])
    for core,label in [(True,'Core'),(False,'Portfolio')]:
        lines+=['','structure '+label+' : Prop where']
        if not core: lines.append('  core : Core')
        lines+=['  '+k.lower()+' : Goal'+k for k in names(db,core)]
    lines+=['']
    for k in order:
        i=db[k]
        obj='Core' if i['main'] else 'Portfolio'
        head=i['name'] if i['provided'] else 'p.'+k.lower()
        def use(j):
            arg='p.core' if db[j]['main'] and not i['main'] else 'p'
            return '(build'+j+(' '+arg if j not in closed else '')+')'
        args=''.join(' '+use(j) for j in i['inputs'])
        if k in closed: binder=''
        else: binder=' (p : '+obj+')'
        lines+=['theorem build'+k+binder+' : '+k+' :=','  '+head+args]
    lines+=['','theorem main (p : Core) : '+TARGET+' :=',
            '  ⟨buildM901 p, buildM902 p, buildM903 p, buildM904 p⟩','']
    for part in range(1,10):
        n=str(part)
        ks=[k for k in db if k[1]==n]
        lines+=['structure Results'+n+' : Prop where']+['  r'+k+' : '+k for k in ks]
        lines+=['','theorem part'+n+' (p : Portfolio) : Results'+n+' where']
        for k in ks:
            arg='' if k in closed else (' p.core' if db[k]['main'] else ' p')
            lines+=['  r'+k+' := build'+k+arg]
        lines+=['']
    lines+=['structure Results : Prop where']+['  set'+str(n)+' : Results'+str(n) for n in range(1,10)]
    lines+=['','theorem full (p : Portfolio) : Results where']+['  set'+str(n)+' := part'+str(n)+' p' for n in range(1,10)]
    return '\n'.join(lines+['','#print axioms Sphere.Tasks.main','#print axioms Sphere.Tasks.full','end Sphere.Tasks',''])

def finish(db,main_only):
    selected=names(db,True)+([] if main_only else names(db,False))
    out=['import SphereTasks.Composition']+['import SphereProofs.'+k for k in selected]
    out+=['','namespace Sphere.Delivered','open Sphere.Tasks MeasureTheory','set_option maxHeartbeats 4000000',
        'set_option maxRecDepth 4096','theorem inputs : Core where']
    out+=['  '+k.lower()+' := @'+db[k]['name'] for k in names(db,True)]
    out+=['theorem finalMain : '+TARGET+' := Sphere.Tasks.main inputs','#print axioms Sphere.Delivered.finalMain']
    if not main_only:
        out+=['theorem otherInputs : Portfolio where','  core := inputs']
        out+=['  '+k.lower()+' := @'+db[k]['name'] for k in names(db,False)]
        out+=['theorem finalFull : Results := Sphere.Tasks.full otherInputs','#print axioms Sphere.Delivered.finalFull']
    return '\n'.join(out+['end Sphere.Delivered',''])

def generate(verify=False,lean_only=False):
    db,order=parse()
    for i in db.values(): put(i['gate'],gate(i),verify)
    put('SphereTasks/Composition.lean',compose(db,order),verify)
    for opt,suffix in [(True,'Main'),(False,'Full')]:
        put('SphereChecks/Finish'+suffix+'.lean.in',finish(db,opt),verify)
    if not lean_only:
        from task_docs import render
        render(db,order,verify)
    print('Outputs',len(db),'Main closure',sum(i['main'] for i in db.values()),'Provided',len(BUILT),'Large',sum('证书' in i['tag'] for i in db.values()),'Longest chain',max(i['height'] for i in db.values()))
    return db
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--lean-only',action='store_true')
    args=p.parse_args()
    generate(args.check,args.lean_only)
