import SphereTasks.Part1B
import SphereTasks.Part6

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace Sphere.Tasks

/- 附录 C。边只取严格上三角，每个点对只有一个坐标。 -/
variable {n m : ℕ}

abbrev ChordIndex (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev EdgeSpace (n : ℕ) := ChordIndex n → ℝ

def gramEdges (X : Points n) : EdgeSpace n := fun e => ⟪X e.val.1,X e.val.2⟫
def edgeVelocity (X v : Points n) : EdgeSpace n :=
  fun e => edgeD X v e.val.1 e.val.2

def gramTangent (X : Points n) : Submodule ℝ (EdgeSpace n) :=
  Submodule.span ℝ {b | ∃ v, Tangent X v ∧ b = edgeVelocity X v}

def constantOnEdges (r : ChordIndex n → ChordIndex n → Prop) : Submodule ℝ (EdgeSpace n) :=
  Submodule.span ℝ {b | ∀ i j, r i j → b i = b j}

def edgeClasses (X : Points n) : Submodule ℝ (EdgeSpace n) :=
  constantOnEdges (fun i j => gramEdges X i = gramEdges X j)

def edgeScalar (x y : EdgeSpace n) := ∑ e, x e * y e
def preservesClasses (X : Points n) (S : Submodule ℝ (EdgeSpace n)) : Prop :=
  ∀ b ∈ S, ∃ w ∈ gramTangent X, w ∈ S ∧ ∀ v ∈ gramTangent X, edgeScalar (b-w) v = 0

def edgeAnalyticFamily (U : Set (Vec m)) (Y : Vec m → Points n)
    (f : Vec m → ℝ → ℝ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧ ∀ a ∈ U,
    AnalyticAt ℝ Y a ∧ Configuration (Y a) ∧ FullRank (Y a) ∧ Spectrum (f a) ∧
    Stationary (f a) (Y a) ∧ Nondegenerate (f a) (Y a) ∧
    (∀ t ∈ InnerValues (Y a), AnalyticAt ℝ
      (fun p : Vec m × ℝ => deriv (f p.1) p.2) (a,t)) ∧
    ∀ b ∈ edgeClasses (Y a), ∃ v : Vec m, ∀ e,
      fderiv ℝ (fun x => deriv (f x) (gramEdges (Y a) e)) a v = b e

def stableGrouping (U : Set (Vec m)) (Y : Vec m → Points n) (a : Vec m) : Prop :=
  a ∈ U ∧ ∀ e h, gramEdges (Y a) e = gramEdges (Y a) h →
    ∀ b ∈ U, gramEdges (Y b) e = gramEdges (Y b) h

-- TASK M851 | 持续等距分组在开稠密集上的识别 | C.1，首段 | - | 普通 | 在连通的开参数域逐一考虑两条边内积之差的实解析函数。恒等为零的差决定持续分组，其余差的零集在域内闭且无内点。移去有限多个这样的集合，证明剩余参数组成开集并在原域中稠密。明确排除偶然相等的参数，后续只在所选参数附近把实际分组视作整条分支上的恒等式。
def M851 : Prop :=
  ∀ (n m : ℕ) (U : Set (Vec m)) (Y : Vec m → Points n) f,
    edgeAnalyticFamily U Y f →
    IsOpen {a | stableGrouping U Y a} ∧ U ⊆ closure {a | stableGrouping U Y a}

-- TASK M852 | 谱微分像和正交投影不变性 | C.1，谱微分 | M125,M129,M130 | 普通 | 在去掉旋转的切片上微分驻点方程，利用正定 Hessian 的逆与各内积处力值可独立改变的条件得到边向量的微分像。持续分组使所得自伴算子保持组内常值子空间，通过非零特征值上的多项式插值取正交投影。交付投影保持分组，以及分支微分像恰等于切空间和组内常值空间的交。
def M852 : Prop :=
  ∀ (n m : ℕ) (U : Set (Vec m)) (Y : Vec m → Points n) f,
    edgeAnalyticFamily U Y f → ∀ a, stableGrouping U Y a →
      preservesClasses (Y a) (edgeClasses (Y a)) ∧
      Set.range (fun v => fderiv ℝ (fun x => gramEdges (Y x)) a v) =
        {b | b ∈ gramTangent (Y a) ∧ b ∈ edgeClasses (Y a)}

-- TASK M853 | 与切空间投影相容的最粗细分 | C.1，分组细分 | - | 普通 | 从实际内积相等的分组开始，计算正交投影每行在各组中的系数和。若同组两行的和向量不同，就按该向量细分。每次非平凡拆分严格增加组数，有限步终止。利用粗组指示向量等于细组指示向量之和证明任何相容细分都要保留已作出的拆分，故最终结果在所有相容细分中最粗。
def M853 : Prop :=
  ∀ (n : ℕ) (X : Points n),
    ∃ r : ChordIndex n → ChordIndex n → Prop, Equivalence r ∧
      (∀ e h, r e h → gramEdges X e = gramEdges X h) ∧
      preservesClasses X (constantOnEdges r) ∧
      ∀ s : ChordIndex n → ChordIndex n → Prop, Equivalence s →
        (∀ e h, s e h → gramEdges X e = gramEdges X h) →
        preservesClasses X (constantOnEdges s) → ∀ e h, s e h → r e h

def blockIntersection (X : Points n) := gramTangent X ⊓ edgeClasses X
def persistentAt (X : Points 7) : Prop :=
  ∃ (m : ℕ) (U : Set (Vec m)) (Y : Vec m → Points 7) (f : Vec m → ℝ → ℝ) (a : Vec m),
    edgeAnalyticFamily U Y f ∧ stableGrouping U Y a ∧ X = Y a

-- TASK M854 | 相等关系约束下的局部满射 | C.1，局部几何 | M852,M130 | 普通 | 在满秩构型的局部 Gram 流形上挑出独立的组内差等式，利用隐函数定理得到给定维数的子流形。分支微分像已等于它的切空间，故分支像包含该子流形的局部邻域。交付任意保持组内相等关系的小几何变形的同 Gram 代表以及任意指定切速度的二阶可微路径，路径允许调整整体旋转。
def M854 : Prop :=
  ∀ (n m : ℕ) (U : Set (Vec m)) (Y : Vec m → Points n) f,
    edgeAnalyticFamily U Y f → ∀ a, stableGrouping U Y a →
    let X := Y a
    (∀ᶠ Z in 𝓝 X, Configuration Z → gramEdges Z ∈ edgeClasses X →
      ∃ b ∈ U, gramEdges (Y b) = gramEdges Z) ∧
    ∀ v, Tangent X v → edgeVelocity X v ∈ edgeClasses X →
      ∃ γ : ℝ → Points n, γ 0 = X ∧ HasDerivAt γ v 0 ∧ ContDiffAt ℝ 2 γ 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ gramEdges (γ t) ∈ edgeClasses X

def smallSeven (X : Points 7) : Prop :=
  Configuration X ∧ MaxLe X sevenCut ∧ Trivial X

def outerSeven (X : Points 7) (i : Fin 7) : Fin 3 → Fin 3 → ℝ :=
  fun a b => X i a * X i b

def outerRank (X : Points 7) := Module.finrank ℝ (Submodule.span ℝ (Set.range (outerSeven X)))

-- TASK M855 | 小最大内积的七点几何和五个独立二次评价 | C.1，七点几何 | - | 普通 | 用近对跖轴的高度界和五点方位角间隙先排除极负端点。若四点共大圆，则从四段间隙控制另三点投影并用同侧两点内积产生矛盾。任选五点和一个目标点，另外四点中选一个避开共面坏对的完美匹配，两条消去线性式相乘即可分离目标点，由此求得任意五个外积线性独立。
def M855 : Prop :=
  ∀ X, smallSeven X →
    (∀ t ∈ InnerValues X, -499/500 < t) ∧
    (∀ i : Fin 4 → Fin 7, Function.Injective i → FullRank (X ∘ i)) ∧
    (∀ i : Fin 5 → Fin 7, Function.Injective i → LinearIndependent ℝ (outerSeven X ∘ i)) ∧
    5 ≤ outerRank X

def repeatedEdges (X : Points 7) : Set (ChordIndex 7) :=
  {e | ∃ h, e ≠ h ∧ gramEdges X e = gramEdges X h}

def tangentRank7 (X : Points 7) := Module.finrank ℝ (blockIntersection X)
def stressNull (X : Points 7) (a : EdgeSpace 7) : Prop :=
  (∀ b ∈ gramTangent X, edgeScalar a b = 0) ∧
  (∀ b ∈ edgeClasses X, edgeScalar a b = 0)

-- TASK M856 | 法向应力与受限二阶变分 | C.1，秩间隙 | M852,M854,M855 | 普通 | 用七点任意四行满秩证明核基中任意两行独立，再由线性因子的唯一分解排除仅支撑于两条边的非零切向量。把同组两边之差正交投影到法向空间得到非零应力。沿保持分组的二阶曲线求导，应力平衡消去加速度，剩下带系数的球面二次型在允许速度上恒为零，求和按无序边计。
def M856 : Prop :=
  ∀ X, smallSeven X → persistentAt X → (repeatedEdges X).Nonempty →
    (∃ a, stressNull X a ∧ a ≠ 0) ∧
    ∀ a, stressNull X a → ∀ v, Tangent X v → edgeVelocity X v ∈ edgeClasses X →
      (∑ e : ChordIndex 7, a e *
        (2*⟪v e.val.1,v e.val.2⟫ - gramEdges X e*(‖v e.val.1‖^2+‖v e.val.2‖^2))) = 0

-- TASK M857 | 持续分组的秩间隙 | C.1，秩间隙 | M634,M852,M855,M856 | 普通 | 由分组投影不变性把控制秩换为共同切空间维数，极负匹配给出下界二。若存在重复边，非零应力矩阵迹为零，压缩到四维核后按惯性指数估计全迷向子空间余维。秩二时用五个独立二次评价证明对应六维投影满射，秩至少三时用余维损失估计。分开交付无重复与有重复两种结论。
def M857 : Prop :=
  ∀ X, smallSeven X → persistentAt X →
    EdgeRank X (tangentRank7 X) ∧ ¬ EdgeRank X (tangentRank7 X+1) ∧
    (repeatedEdges X = ∅ → tangentRank7 X = 11) ∧
    ((repeatedEdges X).Nonempty → 2 ≤ tangentRank7 X ∧ tangentRank7 X ≤ 8)

def noCutVertex (X : Points 7) : Prop :=
  ∀ (i : Fin 7) (A : Set (Fin 7)), i ∉ A → A.Nonempty →
    (∃ j, j ≠ i ∧ j ∉ A) →
    ∃ e ∈ repeatedEdges X, e.val.1 ≠ i ∧ e.val.2 ≠ i ∧
      ((e.val.1 ∈ A ∧ e.val.2 ∉ A) ∨ (e.val.2 ∈ A ∧ e.val.1 ∉ A))

-- TASK M858 | 重复边图的二顶点连通性 | C.2，二顶点连通性 | M852,M854,M855,M856 | 普通 | 若图能分成至多共有一个顶点的两块，按力矩平衡分拆应力。单独转动一块后借助局部满射和解析延拓保持同一非零切向量。两块不交时跨边微分迫使所有速度来自整体旋转，有割点时改取方位差为零和半周并传播高度微分。另处理一侧高度全零。交付删去任意顶点后每个非平凡割均有跨边。
def M858 : Prop :=
  ∀ X, smallSeven X → persistentAt X → (repeatedEdges X).Nonempty → noCutVertex X

-- TASK M859 | 单次出现的边的微分秩 | C.2，重复边至少十一条 | M855 | 普通 | 对重复边图的补图按所有顶点排列逐个加入顶点。限制到新切平面的秩相加给出总秩下界，二顶点连通使补图度数至多四。两个已有邻点的例外来自共大圆三元组，其坏对互不相交。对零至四度分别算平均秩至少为度数的三分之一，再用握手公式和秩的整数性整理为无除法不等式。
def M859 : Prop :=
  ∀ X, smallSeven X → noCutVertex X →
    let H := (repeatedEdges X)ᶜ
    let V := Submodule.span ℝ {b : H → ℝ | ∃ v, Tangent X v ∧ ∀ e, b e = edgeVelocity X v e.val}
    2*H.ncard ≤ 3*Module.finrank ℝ V

-- TASK M860 | 重复边至少十一条 | C.2，二维应力矩阵束 | M856,M857,M858,M859,M852,M855 | 普通 | 先用补图秩下界排除八条以下及八条，九条和十条时余维只能为三。取两个独立应力，所有非零组合均为秩二无迹矩阵。用 Schur 补分出固定二维支撑和共同因子两种情形，前者违反连通性，后者按核向量支撑和相反行对数计数。若仅涉及六个顶点，还须加上第七点的关联边。
def M860 : Prop :=
  ∀ X, smallSeven X → persistentAt X → (repeatedEdges X).Nonempty →
    11 ≤ (repeatedEdges X).ncard

-- TASK M861 | 至少有一组三条或更多边 | C.2，每组至多两弦时的刚性 | M852,M855 | 普通 | 若每组至多两弦，关于组内常值空间的反射是保持应力空间的边置换。先刻画至多六条边的极小应力支撑，再由共大圆三角形和四点完全图的重叠计数恢复邻接关系。六条两两相邻边恢复一个顶点，故边置换来自顶点置换。重复组使它非恒等，结合 Gram 矩阵不变性得到矛盾。
def M861 : Prop :=
  ∀ X, smallSeven X → persistentAt X → (repeatedEdges X).Nonempty →
    ∃ t : ℝ, 3 ≤ {e | gramEdges X e = t}.ncard


def kernelSet7 (X : Points 7) := {z : Vec 7 | (∑ i, z i • X i) = 0}

def edgeBilinear (a : EdgeSpace 7) (z w : Vec 7) : ℝ :=
  ∑ e : ChordIndex 7, a e * (z e.val.1 * w e.val.2 + z e.val.2 * w e.val.1)

def blockRank7 (X : Points 7) := Module.finrank ℝ (edgeClasses X) - tangentRank7 X

-- TASK M862 | 核空间上的二阶压缩 | C.3，首段 | M854,M855 | 普通 | 将保持分组的曲线写成逐行点坐标。两次求导 Gram 矩阵并把双线性型限制在核上，含加速度的两项都消失，剩下两倍速度乘积。交付对任一允许初速，存在同一组内常值边向量同时代表所有核向量对上的二次变化。该写法与正块逆矩阵的 Schur 补相符，无须在退化 Gram 矩阵上求逆。
def M862 : Prop :=
  ∀ X, smallSeven X → persistentAt X → ∀ v, Tangent X v → edgeVelocity X v ∈ edgeClasses X →
    ∃ a ∈ edgeClasses X, ∀ z ∈ kernelSet7 X, ∀ w ∈ kernelSet7 X,
      edgeBilinear a z w = 2*⟪∑ i, z i • v i,∑ i, w i • v i⟫

-- TASK M863 | 压缩空间的维数下界 | C.3，结论 h≥3 | M634,M855,M857,M862,M633,M854 | 普通 | 先证明组内常值空间向核的压缩秩等于组数减共同切空间维数，且像包含单位矩阵和全一向量在核上投影的外积。若像仅二维，二阶压缩在两个正交块中至少一块恒零。第一种用极负匹配组的三个特征空间排除，另一种用三维等比例正交矩阵的线性空间和固定核直线族排除。
def M863 : Prop :=
  ∀ X, smallSeven X → persistentAt X →
    let H := Submodule.span ℝ {b : kernelSet7 X → kernelSet7 X → ℝ |
      ∃ a ∈ edgeClasses X, ∀ z w, b z w = edgeBilinear a z.val w.val}
    Module.finrank ℝ H = blockRank7 X ∧ 3 ≤ blockRank7 X

-- TASK M864 | 压缩秩等于三时的分组秩限制 | C.3，结论 h=3 | M862,M863,M855,M854 | 普通 | 将核上双线性型再限制到与全一向量正交的三维子空间，像至多二维。若是二维，同时对角化单位矩阵和另一个对称矩阵，分特征值互异和重根分析各列的像。核对消去该三维空间的自由度至多为二。外积秩为六时，沿固定四维空间的局部曲面比较法向变化，另排除共同切空间四维的情形。
def M864 : Prop :=
  ∀ X, smallSeven X → persistentAt X → blockRank7 X = 3 →
    tangentRank7 X ≤ 4 ∧ (outerRank X = 6 → tangentRank7 X ≤ 3)

def groupControl (X : Points 7) :=
  Module.finrank ℝ (Submodule.span ℝ {b : ℝ → ℝ | ∃ v, Tangent X v ∧ b = groupedD X v})

def groupDifference (X : Points 7) :=
  Module.finrank ℝ (Submodule.span ℝ {b : ChordIndex 7 → ChordIndex 7 → ℝ |
    ∃ v, Tangent X v ∧ ∀ e h,
      b e h = if gramEdges X e = gramEdges X h then edgeVelocity X v e - edgeVelocity X v h else 0})

-- TASK M865 | 瞬时控制秩与组内差秩 | C.3，有界坐标中的联合秩 | M129 | 普通 | 对任意满秩的互异七点，不预设持续等距。组内差微分用所有同组边的两两差表示，证明与各边减去一条代表边同秩。由组内常值空间和切空间的交包含于前者在后者中的投影得到秩和不等式，并证明等号恰为投影不变性。该判断只需当前点的几何，并不要求出现任何能量最低性。
def M865 : Prop :=
  ∀ X : Points 7, Configuration X → FullRank X →
    11 ≤ groupControl X + groupDifference X ∧
    (groupControl X + groupDifference X = 11 ↔ preservesClasses X (edgeClasses X)) ∧
    tangentRank7 X + groupDifference X = 11

def chartSeven (p : Vec 6 × Vec 6) : Points 7 :=
  Fin.cases (xyz 0 0 1) (fun i =>
    let v := p.1 i
    let w := p.2 i
    (1+v^2+w^2)⁻¹ • xyz (2*v) (2*w) (1-v^2-w^2))

def chartBounds7 (p : Vec 6 × Vec 6) : Prop :=
  p.2 0 = 0 ∧ 3/4 < p.1 0 ∧ ∀ i, (p.1 i)^2 + (p.2 i)^2 < 999

def jointSet (r : ℕ) (common : Bool) : Set (Vec 6 × Vec 6) :=
  {p | let X := chartSeven p
       chartBounds7 p ∧ smallSeven X ∧
       (if common then ⟪X 0,X 1⟫ = ⟪X 0,X 2⟫ else ⟪X 0,X 1⟫ = ⟪X 2,X 3⟫) ∧
       groupControl X = r ∧ groupDifference X = 11-r ∧
       noCutVertex X ∧ 11 ≤ (repeatedEdges X).ncard ∧
       (∃ t, 3 ≤ {e | gramEdges X e = t}.ncard) ∧
       3 ≤ blockRank7 X ∧ (blockRank7 X = 3 → r ≤ 4 ∧ (outerRank X = 6 → r ≤ 3))}

-- TASK M866 | 十四个候选集的坐标与非严格维数界 | C.3，有界坐标中的联合秩 | M855,M857,M858,M860,M861,M863,M864,M865 | 普通 | 固定北极和第二点方位，用内积上下界证明极射坐标严格有界。将任意重复的一对边重标号为共享端点或四端点互异的标准等式，核对各项必要条件。固定实际分组以后，选组内差的独立行用隐函数定理得局部维数上界，再利用可数局部覆盖与有限分组并集。这里只交付非严格上界。
def M866 : Prop :=
  (∀ X, smallSeven X → persistentAt X → (repeatedEdges X).Nonempty →
    ∃ (b : Bool) (p : Vec 6 × Vec 6), p ∈ jointSet (tangentRank7 X) b ∧
      shape X = shape (chartSeven p)) ∧
  (∀ r : ℕ, 2 ≤ r → r ≤ 8 → ∀ b, dimH (jointSet r b) ≤ (r : ENNReal))

-- TASK M867 | 排除持续等距的条件性维数判据 | C.3，末段 | M851,M852,M854,M857,M866 | 普通 | 只在十四个严格不等式作为明示前提时给出排除结论。若有恒等的两边，取实际分组稳定的邻域，分支微分的秩在该邻域固定，局部满射和固定重标号会在相应候选集中给出同维子流形，违背严格上界。整个分支须满足七点几何限制。实际严格维数尚未确定，不能在验收时抹去前提。
def M867 : Prop :=
  (∀ r : ℕ, 2 ≤ r → r ≤ 8 → ∀ b, dimH (jointSet r b) < (r : ENNReal)) →
  ∀ (m : ℕ) (U : Set (Vec m)) (Y : Vec m → Points 7) f,
    edgeAnalyticFamily U Y f → (∀ a ∈ U, smallSeven (Y a)) →
    ∀ e h, e ≠ h → ∃ a ∈ U, gramEdges (Y a) e ≠ gramEdges (Y a) h


/- C.4 的数表不附加可由三维实向量实现的条件。 -/
def rowOfEight : Fin 8 → ℝ :=
  ![1,-0.81,-0.72,-0.185-Real.sqrt (9223/120000),-0.185+Real.sqrt (9223/120000),
    0.3,0.3,0.3]

def pairTable (i j : Fin 8) : ℝ := rowOfEight ⟨(i.val ^^^ j.val)%8, by omega⟩
def pairLegSum (l : ℕ) := ∑ i, ∑ j, vLegendre l (pairTable i j)

-- TASK M868 | 八点二点条件的代数数表 | C.4 | - | 普通 | 将八个点的形式标号依次写成三位二进制串，按逐位异或分配七个非零差的取值。验证对称性、单位对角、全部非对角项的绝对界和上限、每行的和与平方和及上限边数。共轭两项成对消去根号，得到无序边二阶矩恰达框架下界。这里只要求一份数表，未声称它是球面构型的 Gram 矩阵。
def M868 : Prop :=
  (∀ i j, pairTable i j = pairTable j i ∧
    (i = j → pairTable i j = 1) ∧
    (i ≠ j → |pairTable i j| ≤ 0.81 ∧ pairTable i j ≤ 0.3)) ∧
  (∀ i, (∑ j, pairTable i j) = 0 ∧ (∑ j, pairTable i j^2) = 8/3 ∧
    {j | pairTable i j = 0.3}.ncard = 3) ∧
  (∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j), pairTable i j^2) = 20/3

-- TASK M869 | 二点表的有限阶勒让德和 | C.4，D.9 | M868 | 大数值 | 原数据位于 cert/extra/twopoint40.json，对应 twopoint40.py。交付含八个对角项及两个顺序的全部内积的勒让德和，零次为六十四，一次、二次为零。三至二百五十五次的最小值需以有理数给出并验证在第三次取到。结论不以浮点近似、抽查次数或数值零容差替代等式。
def M869 : Prop :=
  pairLegSum 0 = 64 ∧ pairLegSum 1 = 0 ∧ pairLegSum 2 = 0 ∧
  pairLegSum 3 = 15667/10000 ∧
  ∀ l : ℕ, 3 ≤ l → l ≤ 255 → 15667/10000 ≤ pairLegSum l

-- TASK M870 | 勒让德和的无限尾段 | C.4 | M868,M869 | 普通 | 从勒让德多项式的 Laplace 积分表示取绝对值，将幂估计为指数。利用正弦在四分之一圆周内的弦下界把积分放大到高斯半轴，代入次数和内积范围得到严格小于七分之一的界。八个对角项压过所有可能为负的非对角项，再接有限阶检验，说明该形式数表满足全部二点非负条件。
def M870 : Prop :=
  (∀ (l : ℕ) (t : ℝ), 256 ≤ l → |t| ≤ 0.81 → |vLegendre l t| < 1/7) ∧
    ∀ l : ℕ, 0 ≤ pairLegSum l

/- C.5 只考虑下面给定的核族。任意多项式基转到单项式基后，系数矩阵仍半正定。 -/
def cPoly (d : ℕ) (p : ℝ → ℝ) : Prop :=
  ∃ c : Fin (d+1) → ℝ, ∀ t, p t = ∑ j, c j*t^j.val

def cCentered (j : ℕ) (a b c : ℝ) : ℝ :=
  a^j*(b+c) + b^j*(a+c) + c^j*(a+b) +
    ((1+a)*a^j + (1+b)*b^j + (1+c)*c^j)/3

def cLocal (σ : ℝ) (p : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  let term := fun t u v : ℝ => p t * ((1+σ*t)*(73/25-1-σ*t)/3-(u+σ*v)^2)
  term a b c + term b a c + term c a b

def cTriangles (F : ℝ → ℝ → ℝ → ℝ) (X : Points 8) : ℝ :=
  ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    ∑ l ∈ Finset.univ.filter (fun l => j < l), F ⟪X i,X j⟫ ⟪X i,X l⟫ ⟪X j,X l⟫

def cTriangleDomain (a b c : ℝ) : Prop :=
  a ∈ Set.Icc (-1) 0.3 ∧ b ∈ Set.Icc (-1) 0.3 ∧ c ∈ Set.Icc (-1) 0.3 ∧
  0 ≤ 1+2*a*b*c-a^2-b^2-c^2

def cWeight (d : ℕ) (p : ℝ → ℝ) : Prop :=
  cPoly (2*d-2) p ∧ ∀ t ∈ Set.Icc (-1) 0.3, 0 ≤ p t

def cKernelPair (k i j : ℕ) (a b c : ℝ) : ℝ :=
  (triKernel 8 k (fun t => t^i+t^j) 0 a b c - triKernel 8 k (fun t => t^i-t^j) 0 a b c)/4

def cCertificate (d : ℕ) (B : ℝ) : Prop :=
  ∃ (C : (k : Fin (d+1)) → Matrix (Fin (d-k.val+1)) (Fin (d-k.val+1)) ℝ)
    (β : Fin (2*d+1) → ℝ) (p q : ℝ → ℝ),
    (∀ k, (C k).PosSemidef) ∧ cWeight d p ∧ cWeight d q ∧
    ∀ a b c : ℝ, cTriangleDomain a b c →
      0 ≤ (a^2+b^2+c^2)/6 - B/56 -
        (∑ k, ∑ i, ∑ j, C k i j*cKernelPair k.val i.val j.val a b c) -
        (∑ j, β j*cCentered j.val a b c) - cLocal 1 p a b c - cLocal (-1) q a b c

def cReference : Points 8 :=
  let A := (73+Real.sqrt 1729)/200
  let B := (73-Real.sqrt 1729)/200
  let s := Real.sqrt A
  let t := Real.sqrt B
  let u := Real.sqrt (1-A)
  let v := Real.sqrt (1-B)
  ![xyz u 0 s, xyz (-u) 0 s, xyz 0 v t, xyz 0 (-v) t,
    xyz 0 u (-s), xyz 0 (-u) (-s), xyz v 0 (-t), xyz (-v) 0 (-t)]

-- TASK M871 | 八点参照构型与中心化恒等式 | C.5 | - | 普通 | 将四对点按正文的两种高度和两条水平轴依次排列，直接求和验证中心化和单位长度。用共轭数的和与积化简六类内积及其重数，核验上限和二阶矩目标值。另对任意中心化八点，按顶点展开三角形内的混合幂项，利用每行非对角和为负一证明所有中心化恒等式，允许指数为零。
def M871 : Prop :=
  Configuration cReference ∧ Centered cReference ∧ MaxLe cReference 0.3 ∧
    moment cReference 2 = 16787/2500 ∧
    ∀ (X : Points 8) (j : ℕ), Configuration X → Centered X → cTriangles (cCentered j) X = 0

-- TASK M872 | 局部多项式权重与三点证书的充分性 | C.5 | M602,M871,M122 | 普通 | 在二阶矩不超过参照值时由迹与平方迹推出最大特征值上界。按每条边展开局部项，核对两个端点自身贡献以及正负号，再利用权重非负得到三角形总和非负。对三点核矩阵作平方和分解，合并中心化恒等式和逐点不等式，交付任意不超过参照值的候选下界。此题不给出任何具体证书的存在性。
def M872 : Prop :=
  (∀ (X : Points 8) (σ : ℝ) (p : ℝ → ℝ), Configuration X → MaxLe X 0.3 →
    moment X 2 ≤ 16787/2500 → Sign σ → (∀ t ∈ Set.Icc (-1) 0.3, 0 ≤ p t) →
    0 ≤ cTriangles (cLocal σ p) X) ∧
  (∀ (d : ℕ) (B : ℝ), B ≤ 16787/2500 → cCertificate d B →
    ∀ X : Points 8, Configuration X → Centered X → MaxLe X 0.3 → B ≤ moment X 2)

-- TASK M873 | 取等权重的因子和区间非负表示 | C.5，区间权重 | M871,M872 | 普通 | 从参照构型上局部非负项总和为零推出各个不沿竖轴的向量所对应权重必须消失。负号权重所需的根重数超过次数，正号权重提出端点一次与内部根二次的因子。对剩余奇数次上界的非负多项式作分式代换和偶奇平方分解，交付两个带端点因子的平方和表示，包含零多项式。
def M873 : Prop :=
  ∀ (d : ℕ) (p q : ℝ → ℝ), 5 ≤ d → d ≤ 6 → cWeight d p → cWeight d q →
    cTriangles (cLocal 1 p) cReference = 0 → cTriangles (cLocal (-1) q) cReference = 0 →
    (∀ t, q t = 0) ∧
    ∃ (m : ℕ) (g h : Fin m → ℝ → ℝ), (∀ i, cPoly (d-5) (g i) ∧ cPoly (d-5) (h i)) ∧
      ∀ t, p t = (0.3-t)*(t+0.9)^2*(t^2+0.73*t+0.09)^2 *
        ((1+t)*(∑ i, g i t ^ 2) + (0.3-t)*(∑ i, h i t ^ 2))

-- TASK M874 | 二至四阶的系数秩矛盾 | C.5，D.9 | M871,M872 | 大数值 | 原证书位于 cert/extra/jets42.py 与 face42.py。对次数参数二、三、四和给定参照二阶矩，交付所定义逐点非负证书的不存在性。允许任意实系数的中心化恒等式、每个半正定核块及正负两种区间非负多项式权重。不得将所排除的对象扩大到其他三点核或真实球面构型。
def M874 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ¬ cCertificate d (16787/2500)

-- TASK M875 | 五、六阶完整区间权重族的精确不可行性 | C.5，D.9 | M871,M872,M873 | 大数值 | 原证书位于 cert/extra/verify43.py 和 farkas_interval5_20.json、farkas_interval6_20.json。交付次数五、六时完整区间权重族的不存在性，系数均为实数。结论仅涉及上述单项式基下的半正定核块、中心化恒等式、指定局部项及三角形域，较小子族的否定证书不能代替本题。
def M875 : Prop :=
  ∀ d : ℕ, 5 ≤ d → d ≤ 6 → ¬ cCertificate d (16787/2500)

-- TASK M876 | 指定三点证书族的次数限制 | C.5，结论 | M874,M875 | 普通 | 对不同次数的核矩阵补零行列，新增的中心化项系数取零，多项式升到较大次数时也补零系数，由此证明低次数证书自动是高次数证书。用二阶结果兼顾零及一次，再合并其余次数。排除范围仅为明定的逐点非负证书族至六阶，不涉及更高阶方法，也不能据此否定参照构型的真实最优性。
def M876 : Prop :=
  ∀ d : ℕ, d ≤ 6 → ¬ cCertificate d (16787/2500)

end Sphere.Tasks

