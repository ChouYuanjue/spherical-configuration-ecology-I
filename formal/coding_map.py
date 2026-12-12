"""Index and independently compose the seven- and eight-point spherical-code tasks."""
from make_tasks import ROOT, BUILT, read, check, put
import re

ENDS = ('M586','M587','M588','M590','M591')
GROUPS = [
    ('最优值与取等构型的回推',[150,151,152,159], 2),
    ('接触方向与四环几何',[149,153,154,155,156,157,158],3),
    ('度数、标号与有限图覆盖',list(range(160,170)),6),
    ('四环角的对合、凹性与比较',[170,178,171,172],4),
    ('连续接触五环的排除',[173,174,175,176,177],5),
    ('有效顶点至多七个',[179,180,181,182],7),
    ('八个有效顶点与总分类',[183,184,185,186],8),
    ('取等标号、刚性与步距',[187,188,189,190,191,192],9),
    ('接回第五部分',[586,587,588,590,591],9)]
INDEX='13-球面编码证明与分工.md'
SECS={'M'+str(k):[sec] for _,ks,sec in GROUPS for k in ks}
for k,ns in {156:[3,6],157:[3,4],158:[5,8],170:[3,4],178:[4,7],185:[5,8],186:[6,7,8],187:[9,10],188:[10],192:[10],590:[10],591:[10]}.items():
    SECS['M'+str(k)]=ns

def assign(db):
    coding={k for k,v in db.items() if 'Part1Tam' in v['module']} | set(ENDS)
    check(coding==set(SECS) and all(db[k]['main'] for k in coding),'Spherical code inventory or closure')
    boundary={m for k in coding for m in db[k]['inputs'] if m not in coding}
    check(boundary=={'M517'},'Unexpected external inputs for spherical codes')
    for k in coding:
        v=db[k]
        v['codingSections']=SECS[k]
        v['codingURL']='external/Tammes.md#code'+str(SECS[k][0])
    return coding

def bundle(db,order,coding,verify):
    # Never use the assembled main theorem as a hypothesis. Only the proof
    # files for reviewed conditional steps and explicit outstanding fields.
    known=coding & BUILT
    todo=coding-known
    seq=[k for k in order if k in coding]
    lean=['import SphereTasks.Part1TamCases']+['import SphereProofs.'+k for k in sorted(known)]
    lean+=['','namespace Sphere.CodingCheck','open Sphere.Tasks','',
           'structure Inputs : Prop where']
    for k in sorted(todo):
        lean.append('  '+k.lower()+' : '+db[k]['type'])
    lean+=['','theorem five (reference : M517) (h : Inputs) :','    M586 ∧ M587 ∧ M588 ∧ M590 ∧ M591 := by']
    value={'M517':'reference'}
    for k in seq:
        i=db[k]
        head=i['name'] if k in known else 'h.'+k.lower()
        args=''.join(' '+value[j] for j in i['inputs'])
        value[k]='v'+k[1:]
        lean.append('  have '+value[k]+' : '+k+' := '+head+args)
    lean+=['  exact ⟨'+', '.join(value[k] for k in ENDS)+'⟩','','#print axioms Sphere.CodingCheck.five','end Sphere.CodingCheck']
    put('external/Tammes.lean','\n'.join(lean),verify)
    def ref(k):return f'[{k}](任务卡/{k}.md)'
    def refs(ks):return '、'.join(ref(k) for k in ks) or '无'
    lines=['# 七点与八点最优球面编码的形式化分工','',
        '原文[第 8.1 节第 3787 行](../论文全文/七点与八点球面完全单调能量的全局实现与几何分类.md#L3787)引用最优球面编码。新增的几何推导见[独立数学证明](external/Tammes.md)。本表把证明分到第一部分的 M149–M192。第五部分的五个原结论保留原题面和原编号。每个编号都是独立的 Lean 任务，表内顺序按研究内容安排。点击任务可见全部直接前提、原文位置、推导和验收文件。','',
        '## 如何共同完成五项结论','',
        '七点与八点的极值问题共用紧性与接触数下降。移动后保留下来的孤立点是回推等号的关键。终态的局部角约束把一般球面构型变成有限图问题。图的枚举只给出十六种可能，接下来须用四环角的严格不等式和有向五环排除不可实现的图。最后分别识别两张取等图，恢复完整内积表。','',
        '整个专项只从外部取 [M517](任务卡/M517.md) 的参照资料。它由原工程另行证明。七点调用根的区间、多项式和参照互异单位条件。八点下界与取等恢复都不使用 M517，也不依赖 M589。七点的三个输出交给 [M518](任务卡/M518.md)，八点两个输出交给 [M519](任务卡/M519.md)。原来的七点和八点实现证明继续使用这两个结论。','',
        '若负责一项证明，只导入卡片列出的题面模块及所需数学库。上游条件以显式形参传入。定理是条件命题时，验收完成表示给定这些条件后能推出指定结论。单项验收不要求上游已经交付。','',
        f'专项共有 {len(coding)} 项，其中新增 {len(coding)-len(ENDS)} 项，保留 {len(ENDS)} 项。基线提供 {len(known)} 份证明。[独立组合](external/Tammes.lean)把其余 {len(todo)} 个条件题面和 M517 作为显式输入，输出原五项结论。最终还要由主工程以实际证明代入每个未完成的输入。最新状态以[认领登记](认领登记.md)为准。','',
        '初次参与可先看 [M150](任务卡/M150.md) 的矩估计、[M153](任务卡/M153.md) 的三维几何或 [M160](任务卡/M160.md) 的有限图重排。M163–M168 只作有限图检查，不涉及浮点数或区间证书。运行 [check_tammes.py](external/check_tammes.py) 可取得置换表。必须在 Lean 中证明表的覆盖与每行的等价。','',
        '## 题面约定','',
        '公共定义在 `Sphere.Tasks.Coding` 中。`contact X t i j` 包含标号不同和内积等于 t。`MaxLe` 只读递增标号。`Stable` 打包互异单位、取得最大内积、阈值范围和切向不可移动性。`Limits` 分点数保留七点精确根条件或八点严格粗界。`Realizes G D` 中置换从代表表指向原标号，空余行是孤立点。`LocalFacts` 同时提供循环次序、短环连续性和四环的角公式。整体量词可直接在[几何题面](SphereTasks/Part1TamLocal.lean)及[分类题面](SphereTasks/Part1TamCases.lean)读取。','',
        '`turnDet a v b` 的中间向量是顶点。`angleAt X t a b` 省去中心，因为两条接触边内积相同，故角只依赖首尾两点。`adjacentAngle` 是附录第 4 节的函数 $f$，用第一象限半角的余弦确定。所有反三角函数取实数主值。','']
    for label,ids,_ in GROUPS:
        lines+=['## '+label,'','|任务与说明|直接输入|直接使用者|核验状态|','|---|---|---|---|']
        for j in ids:
            k='M'+str(j)
            v=db[k]
            lines.append(f"|{ref(k)}　{v['title']}|{refs(v['inputs'])}|{refs(v['users'])}|{v['recognition']}|")
        lines.append('')
    lines+=['## 本地核验','',
            '在 `formal` 目录执行以下命令。第一条独立验收已提供的重标号证明，第二条检查整个专项的条件组合及公理，第三条复算图表。其余任务按卡片的独立命令核验。','',
            '```sh','python -X utf8 -B accept.py M187','python -X utf8 -B accept.py --coding','python -X utf8 -B external/check_tammes.py --witness','```']
    put(INDEX,'\n'.join(lines),verify)

def contract_details(i):
    """Quote the exact definitions that contain the mathematical quantifiers."""
    at={}
    for src in (ROOT/'SphereTasks').glob('Part1Tam*.lean'):
        text=read(src)
        for match in re.finditer(r"^(?:def|structure|inductive) (\w+)[\s\S]*?(?=\n\n|\Z)",text,re.M):
            at[match[1]]=(src.name,text.count('\n',0,match.start())+1,match[0])
    names=[key for key in i['definitions'] if key in at]
    if not names:return []
    expanded=set()
    blocks=[]
    while names:
        key=names.pop(0)
        if key in expanded:continue
        expanded.add(key)
        src,line,body=at[key]
        blocks.extend([f'[`{key}`](../SphereTasks/{src}#L{line})','', '```lean',body,'```',''])
        names.extend(name for name in re.findall(r"\b\w+\b",body) if name in at and name not in expanded)
    return ['<details>','<summary>展开题面使用的球面编码定义</summary>','',
            '以下摘录与题面源文件同步。省略外层命名空间、记号和公共变量声明。','',*blocks,'</details>','']
