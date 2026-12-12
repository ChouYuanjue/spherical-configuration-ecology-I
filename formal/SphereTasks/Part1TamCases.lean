import SphereTasks.Part1TamLocal

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Tasks
namespace Coding

def ExcludedDiagram (D : Diagram) : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → Limits n t →
    LocalFacts X t → Realizes (contact X t) D → False

def sevenPattern (X : Points 7) : Prop :=
  ∀ e ∈ sevenCodeEdges, ⟪X e.1,X e.2⟫ = codeM

end Coding
open Coding

-- TASK M179 | 两个等边三角形与第七个单位点 | 8.1，编码补证第 7 节 | - | 普通 | 设两组三点各自等角，第二组三点在第一组三点之和上的内积相等，跨组内积有共同上界。证明两组向量和互为相反向量，利用二次矩排除与六点都满足上界的额外单位点。
def M179 : Prop :=
  ∀ (A B : Points 3) (t : ℝ), 0 < t → t < 1/4 → UnitPoints A → UnitPoints B →
    (∀ i j, i ≠ j → ⟪A i,A j⟫ = t) → (∀ i j, i ≠ j → ⟪B i,B j⟫ = t) →
    (∀ i j, ⟪A i,B j⟫ ≤ t) → (∀ i j, ⟪B i,∑ k, A k⟫ = ⟪B j,∑ k, A k⟫) →
    ∀ u : E, ‖u‖ = 1 → (∀ i, ⟪u,A i⟫ ≤ t) → (∀ i, ⟪u,B i⟫ ≤ t) → False

-- TASK M180 | 排除六个有效顶点的三棱柱图 | 8.1，编码补证第 7 节 | M170,M171,M178,M179 | 普通 | 从 6A 的六个角和方程求出两种角的交错关系。七点情形以余点和两个三角形作比较，八点情形用不动点给出的角和上界。
def M180 : Prop := ExcludedDiagram .g6A

-- TASK M181 | 七点图 7A 的根与点数 | 8.1，编码补证第 7 节 | M170 | 普通 | 由三个四度点和第六号顶点的间隙和求出三倍角的余弦。得到三次多项式零点后，在七点分支识别参照根，在八点分支用严格粗界排除孤立点。
def M181 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → Limits n t →
    LocalFacts X t → Realizes (contact X t) .g7A → n = 7 ∧ t = codeM

-- TASK M182 | 由四分之一角的正切积排除图 7B | 8.1，编码补证第 7 节 | M170 | 普通 | 从 7B 的四环角方程求得正切积，同时保留严格下界与非严格上界。分别与七点参照根及八点的粗界比较。
def M182 : Prop := ExcludedDiagram .g7B

-- TASK M183 | 八点的等号图与局部角和排除 | 8.1，编码补证第 8 节 | M170,M178 | 普通 | 对图 8A 用两个相邻的剩余角给出取等条件。对 8B、8C、8D、8E、8I 用单个顶点或几个顶点的角和排除。8I 只能对没有标出的间隙使用严格小于圆周率的条件。
def M183 : Prop :=
  (∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → Limits n t →
    LocalFacts X t → Realizes (contact X t) .g8A → n = 8 ∧ t = codeQ) ∧
  ExcludedDiagram .g8B ∧ ExcludedDiagram .g8C ∧ ExcludedDiagram .g8D ∧
  ExcludedDiagram .g8E ∧ ExcludedDiagram .g8I

-- TASK M184 | 凹性排除四组八点图 | 8.1，编码补证第 8 节 | M170,M172 | 普通 | 在 8F、8G、8J 和 8L 中，固定两个或三个角之和后，对同一四环的相邻角使用严格下界。特别要把 8L 的全图求和写成每个角各计两次的恒等式。
def M184 : Prop :=
  ExcludedDiagram .g8F ∧ ExcludedDiagram .g8G ∧
  ExcludedDiagram .g8J ∧ ExcludedDiagram .g8L

-- TASK M185 | 有向短环排除图 8H、8K、8M | 8.1，编码补证第 5、8 节 | M158,M177 | 普通 | 追踪三角形及四环的有向后继。8H 与 8K 强迫一个五环，8M 强迫两个不同四环同向使用一条边。保留所有环同时反向的可能，逐一排除。
def M185 : Prop :=
  ExcludedDiagram .g8H ∧ ExcludedDiagram .g8K ∧ ExcludedDiagram .g8M

-- TASK M186 | 从全部接触图得到两个取等分支 | 8.1，编码补证第 6–8 节 | M154,M155,M156,M157,M169,M180,M181,M182,M183,M184,M185 | 组合 | 同一构型先生成完整接触关系和局部角资料。对十六个候选逐一应用对应引理，留下点数、阈值和接触图同时确定的两种结果。
def M186 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → Limits n t →
    (n = 7 ∧ t = codeM ∧ Realizes (contact X t) .g7A) ∨
    (n = 8 ∧ t = codeQ ∧ Realizes (contact X t) .g8A)

-- TASK M187 | 两张取等图的无孤立点性与标号 | 8.1、8.2、8.4，编码补证第 9–10 节 | - | 普通 | 把代表图编号送到原始标号，逐行证明两图都没有孤立点。七点输出指定的十二条接触边，八点输出同一个置换下的步距一和二。
def M187 : Prop :=
  (∀ X : Points 7, Realizes (contact X codeM) .g7A → ¬ Isolated X codeM ∧ hasSevenCodeEdges X) ∧
  ∀ X : Points 8, Realizes (contact X codeQ) .g8A → ¬ Isolated X codeQ ∧ Cycle X

-- TASK M188 | 八点不可移动构型的完整结论 | 8.1，编码补证第 10 节 | M150,M186,M187 | 组合 | 从八点的严格粗界取得对应的阈值条件。排除七点分支，先改写阈值，再将接触图变成循环标号和无孤立点性。
def M188 : Prop := Classify 8 codeQ Cycle

-- TASK M189 | 七点不可移动构型的完整结论 | 8.1，编码补证第 9 节 | M517,M186,M187 | 组合 | 从参照题面只取根的区间和多项式。证明七点阈值小于八点阈值，应用共用分类并排除八点分支，把接触图重标为北极及两组三点。
def M189 : Prop := Classify 7 codeM hasSevenCodeEdges

-- TASK M190 | 七点参照的指定十二条接触等式 | 8.2，编码补证第 9 节 | M517 | 普通 | 直接核对标准构型的极点、下环及交错跨层边。已有接触总数不能指定究竟是哪十二条边，故须利用显式参数和固定编号。
def M190 : Prop := sevenPattern optSeven

-- TASK M191 | 同一七点接触标号的刚性 | 8.2，编码补证第 9 节 | M517,M153 | 普通 | 假定两组互异单位点分别实现同一套指定的接触等式。由三点下环和两球交线确定三个上环点，再由线性方程恢复北极对下环的内积。结果按原编号逐项相等。
def M191 : Prop :=
  ∀ X Y : Points 7, Configuration X → Configuration Y → sevenPattern X → sevenPattern Y →
    ∀ i j, ⟪X i,X j⟫ = ⟪Y i,Y j⟫

-- TASK M192 | 八点循环递推与全部步距内积 | 8.4，编码补证第 10 节 | M153 | 普通 | 仅从循环接触等式推导四项递推。算出步距三和四，其余步距由对称性恢复，最终回到原始标号。不得假设循环已经按参照坐标放置。
def M192 : Prop := ReadCycle

end Sphere.Tasks
