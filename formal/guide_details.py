"""Join checked proof notes and source spans to the fixed Lean targets."""
import hashlib, json, re
from collections import defaultdict
from make_tasks import ROOT, SOURCES, check, read, put
from check_guide_refs import candidates, probe

ORIGINAL='七点与八点球面完全单调能量的全局实现与几何分类.md'
HASH='2219c68ccddb57f138fa91d98717f4c98a1315e19fe01760e43b64f4ecca4e67'
API='12-Lean声明索引.md'
GROUPS=('1289','15','34','678','Coding')

def table(prefix,n,db):
    rows={}
    for group in GROUPS:
        for j,row in enumerate(read(ROOT/(prefix+group+'.txt')).splitlines(),1):
            cells=[a.strip() for a in row.split('|')]
            k=cells[0]
            check(len(cells)==n and all(cells) and k in db and k not in rows,
                  f'Bad {prefix}{group} line {j} / {k}')
            rows[k]=cells[1:]
    check(set(rows)==set(db),f'Incomplete {prefix} '+str(set(db)-set(rows)))
    return rows

def symbols():
    result=defaultdict(list)
    for f in [ROOT/s for s in ('SphereSpace.lean','SphereStatements.lean','SphereFinite.lean','SphereAssembly.lean','SphereTasks/Common.lean')]+SOURCES:
        for n,s in enumerate(read(f).splitlines(),1):
            m=re.match(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive|class) ([\w\']+)',s)
            if m and not re.fullmatch(r'M\d{3}',m[1]):
                result[m[1]].append(f'{f.relative_to(ROOT).as_posix()}#L{n}')
    return {k:v[0] for k,v in result.items() if len(v)==1}

def load_guides(db,verify):
    paper=ROOT.parent/'论文全文'/ORIGINAL
    check(hashlib.sha256(paper.read_bytes()).hexdigest()==HASH,'Manuscript changed. Recheck line references.')
    source=read(paper)
    lines=source.splitlines()
    title=''; sec=''; heads={}
    for j,line in enumerate(lines,1):
        h=re.match(r'^(#{2,6})\s+(.+)',line)
        if h:
            title=h[2].strip().replace('　',' ')
            if len(h[1])<4: sec=title.split()[0] if len(h[1])==3 else ''
        heads[j]=(sec,title)
    names=candidates()
    put('SphereChecks/GuideNames.lean',probe(names),True)
    signatures=json.loads(read(ROOT/'guide_signatures.json'))
    check(set(names)==set(signatures) and all(signatures.values()),'Run check_guide_refs.py --write')
    keys={key:f'decl-{j:03d}' for j,key in enumerate(sorted(names),1)}
    guides=table('guides',4,db)
    anchors=table('anchors',3,db)
    symbols_=symbols()
    uses=defaultdict(list)
    for k,i in sorted(db.items()):
        plan,caution,ls=guides[k]
        nums,step=anchors[k]
        check(len(plan)>=85 and len(caution)>=16 and len(step)>=10,k+' incomplete guide')
        check(all(q in db for q in re.findall(r'\bM\d{3}\b',plan+' '+caution)),k+' invalid task in notes')
        refs=ls.split()
        check(len(refs)==len(set(refs)) and all(s in names for s in refs),k+' duplicate or invalid reference')
        for s in refs: uses[s].append(k)
        spans=[]
        for span in nums.split(','):
            check(re.fullmatch(r'\d+-\d+',span),k+' invalid range')
            a,b=map(int,span.split('-'))
            check(1<=a<=b<=len(lines),k+' out of range')
            keep=[j for j in range(a,b+1) if lines[j-1].strip() and not lines[j-1].startswith('<a id=')]
            check(keep,k+' empty range')
            a,b=keep[0],keep[-1]
            sec,title=heads[a]
            check(title and sec,k+' span missing section '+span)
            phrases=[s for j in keep if not lines[j-1].startswith(('#','|'))
                     for s in re.findall(r'[\u4e00-\u9fff]{7,}',lines[j-1])]
            phrase=next((s[:20] for s in phrases if source.count(s[:20])==1),'')
            phrase={119:'问题预印本给出正五边形双锥的库仑极小性与唯一性',
                    4846:'给出七点库仑势的全局唯一性结论',9515:'后式严格递减，右端点取',
                    147:'两个同 Gram 的坐标矩阵之间' if b>=154 else phrase}.get(a,phrase)
            if phrase: check(source.count(phrase)==1 and any(phrase in lines[j-1] for j in keep),k+' search string')
            spans.append(dict(section=sec,heading=title,start=a,end=b,search=phrase,url=f'../论文全文/{ORIGINAL}#L{a}'))
        used=list(dict.fromkeys(s for s in re.findall(r"[\w']+",i['result']) if s in symbols_))
        i.update(sourceStep=step,sourceSpans=spans,paperURL=spans[0]['url'],
                 leanStrategy=plan,safeguard=caution,
                 declarations=[dict(name=s,module=names[s],url=API+'#'+keys[s]) for s in refs],
                 definitions={s:symbols_[s] for s in used})
    page=['# Lean 声明索引','',
          f'下列 {len(names)} 个声明在本项目工具链中逐个通过了 `#check`。按名称查找可见完整类型、核验时使用的导入模块和引用它的任务。类型保留 Lean 的输出记号。`Init` 中的名称无需额外导入。其余模块可在文件开头按需补入，若已经间接导入则可省略。','',
          '只核对声明的存在和类型。应用前仍须实例化参数，核对定义域、可测性、光滑性等条件。一次导入全部模块的复核文件为 [GuideNames.lean](SphereChecks/GuideNames.lean)，不作为交付文件的依赖。','']
    for key in sorted(names):
        page.extend([f'<a id="{keys[key]}"></a>',f'## `{key}`','',
            ('随 Lean 默认环境提供。' if names[key]=='Init' else f'`import {names[key]}`'),'',
            '```text',signatures[key],'```','',
            '相关任务　'+'、'.join(f'[{k}](任务卡/{k}.md)' for k in uses[key]),''])
    put(API,'\n'.join(page),verify)

def cite(span,prefix='../'):
    a,b=span['start'],span['end']
    desc=f'第 {a} 行' if a==b else f'第 {a}–{b} 行'
    title=span['heading'].replace('|','&#124;')
    if not title.startswith(span['section']):title=span['section']+'　'+title
    return f'[{title} · {desc}]({prefix}{span["url"]})'

def locate(i):
    lines=['## 原文对照','',i['sourceStep'],'']
    for s in i['sourceSpans']:
        lines.append('- '+cite(s)+('　检索「'+s['search']+'」' if s['search'] else ''))
    if i['paperNames']: lines+=['','**对应的编号结果**　'+'、'.join(i['paperNames'])]
    return lines+['']

def formalize(i):
    text=['## Lean 形式化说明','',i['leanStrategy'],'','**核对要点**　'+i['safeguard'],'']
    if i['definitions']:
        text+=['**题面中的定义**　'+'、'.join(f'[`{k}`](../{v})' for k,v in i['definitions'].items()),'']
    text+=['**可查用的声明**　'+'、'.join('[`'+r['name']+'`](../'+r['url']+')' for r in i['declarations']),
          '','点击声明查看完整类型和导入路径。可按证明需要另选引理。','']
    return text
