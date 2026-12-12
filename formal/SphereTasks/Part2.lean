import SphereTasks.Common

noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere.Tasks

open scoped ENNReal Topology
local instance pointsBorel (m : ℕ) : MeasurableSpace (Points m) := borel (Points m)
variable {n : ℕ}

def Laplace (μ : Measure ℝ) (t : ℝ) := ∫ s, expPot s t ∂μ
def PosMeasure (μ : Measure ℝ) : Prop :=
  μ ≠ 0 ∧ μ (Set.Iic 0) = 0 ∧ ∀ t : ℝ, t < 1 → Integrable (fun s => expPot s t) μ
def SupportPos (μ : Measure ℝ) : Set ℝ :=
  {s | 0 < s ∧ ∀ r : ℝ, 0 < r → μ (Metric.ball s r) ≠ 0}
def AtLeastNodes (μ : Measure ℝ) (m : ℕ) : Prop :=
  ∃ a : Fin m → ℝ, Function.Injective a ∧ ∀ i, a i ∈ SupportPos μ
def Extended (μ : Measure ℝ) (X : Points n) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (Energy (dot (expPot s)) X) ∂μ
def ClosedMin (μ : Measure ℝ) (X : Points n) : Prop :=
  UnitPoints X ∧ ∀ Y : Points n, UnitPoints Y → Extended μ X ≤ Extended μ Y

-- TASK M200 | 平移后的完全单调函数与 Hausdorff 矩 | 2.1，正谱表示 | - | 普通 | 固定正平移量后对等距网格做有限差分，用各阶导数的符号检验 Bernstein 基的正性。把质量放在单位区间的网格节点，通过下降阶乘矩和普通矩的误差界取得给定网格的矩测度。再用紧性将网格加密，识别全部正实幂的积分，并由零阶质量排除零点原子。注意没有假设势在零处有限。
def M200 : Prop := ∀ V, Admissible V → ∀ a : ℝ, 0 < a →
  ∃ ν : Measure ℝ, ν Set.univ = ENNReal.ofReal (V a) ∧ ν (Set.Ioc 0 1)ᶜ = 0 ∧
    ∀ t : ℝ, 0 < t → V (a+t) = ∫ y, y ^ t ∂ν

-- TASK M201 | 正谱表示与反向恢复 | 2.1 | M200,M202 | 普通 | 先用负对数变换把单位区间矩换为半轴 Laplace 积分，用整数矩唯一性比较不同平移的测度，消去零指数并把平方弦长换成内积。反向把加法常数移出后还原一个非恒定完全单调势。只要求等式在 t 小于一时成立，必须同时给出零测度的排除和可积性。
def M201 : Prop := ∀ f : ℝ → ℝ, Spectrum f ↔
  ∃ (μ : Measure ℝ) (c : ℝ), PosMeasure μ ∧ ∀ t : ℝ, t < 1 → f t = c + Laplace μ t

-- TASK M202 | 指数积分的逐阶求导与严格正性 | 2.1、3.1 | - | 普通 | 取两个严格小于一的端点，以较大端点的指数控制较小闭区间上乘任意幂次的核。逐阶使用积分下求导，并说明每个导函数在正测度下严格为正。紧支撑测度的版本同样可用于指数变量的零点计数。所有估计均须保留右端点与一的正间隔。
def M202 : Prop := ∀ μ, PosMeasure μ → ∀ (k : ℕ) (t : ℝ), t < 1 →
  DifferentiableAt ℝ (iteratedDeriv k (Laplace μ)) t ∧
  iteratedDeriv k (Laplace μ) t = (∫ s, s^k * expPot s t ∂μ) ∧
  0 < iteratedDeriv k (Laplace μ) t

-- TASK M203 | 闭构型空间上的存在性和互异域稠密性 | 2.1、3.5 | - | 普通 | 直接对非负单指数能量使用 Fatou 引理得下半连续性。紧性给出极小者。用逐点小扰动避开有限个已选点证明互异域稠密。若碰撞处能量有限，用 t 等于一的可积控制得连续性，否则碰撞不能优于互异点。由此先得到互异构型上的比较与闭空间比较的等价，不预设极小者无碰撞。
def M203 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ μ, PosMeasure μ →
  (∃ X : Points n, ClosedMin μ X) ∧
  (∀ X : Points n, Configuration X →
    (Extended μ X = ENNReal.ofReal (Energy (dot (Laplace μ)) X)) ∧
    (ClosedMin μ X ↔ Minimum (dot (Laplace μ)) X))

-- TASK M204 | 七八点碰撞排除和任意势的极小者存在 | 2.1、5.4 | M201,M203,M410,M401 | 普通 | 在闭域上应用共同参照的严格比较。若一处重合，发散情形由有限能量参照排除。有限情形将移位级数从左延拓至一，用非负项单调收敛逐次比较，避免假设端点可导。得到闭域最低者全部互异，再减掉公共常数并用弦长换元给出每个允许势的实际最低者。不可只证明最小值的下确界存在。
def M204 : Prop := ∀ n : ℕ, (n = 7 ∨ n = 8) →
  (∀ μ, PosMeasure μ → ∀ X : Points n, ClosedMin μ X → Configuration X) ∧
  (∀ V, Admissible V → ∃ X : Points n, Minimum (chord V) X) ∧
  (∀ f, Spectrum f → ∃ X : Points n, Minimum (dot f) X)

def diffFactors : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], g => g
  | a::l, g => diffFactors l (fun t => deriv g t - a * g t)
def ZeroBound (g : ℝ → ℝ) (S : Set ℝ) (m : ℕ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → ℝ) (r : Fin k → ℕ), Function.Injective x →
    (∀ i, x i ∈ S ∧ 0 < r i ∧ ∀ j < r i, iteratedDeriv j g (x i) = 0) → (∑ i, r i) ≤ m

-- TASK M205 | 实根微分算子的零点重数界 | 3.1、引理 3.4 | - | 普通 | 用指数因子把每个一阶算子还原为普通求导，应用 Rolle 定理。内点原有重数减一，相邻根之间再添一根。对左半直线版本，连续的有限右端只作为一个简单零点计入。全轴等号情形从最后一个算子逆推最右根右侧的符号。先在任意有限根表上证明，避免对无限集取重数和。
def M205 : Prop := ∀ (a : List ℝ) (g : ℝ → ℝ),
  ((∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g)) →
    (∀ t, 0 < diffFactors a g t) →
    ZeroBound g Set.univ a.length ∧
    (∀ b : ℝ, 0 < a.length → ¬ ZeroBound g (Set.Iic b) (a.length - 1) →
      ∀ t, b < t → 0 < g t)) ∧
  (∀ b : ℝ, (∀ k : ℕ, ∀ x < b, DifferentiableAt ℝ (iteratedDeriv k g) x) →
    ContinuousWithinAt g (Set.Iic b) b → (∀ t < b, 0 < diffFactors a g t) →
    ZeroBound g (Set.Iio b) (if g b = 0 then a.length - 1 else a.length))

-- TASK M206 | 合流指数族与指数积分的消去 | 3.1、引理 3.4 | M205,M202 | 普通 | 每个多项式按系数表给出，保留一项非零多项式，其他项逐项用相应的一阶微分因子消去。保留项的首项系数不消失，得指数多项式零点界。对积分差逐阶交换微分和积分，得到同一因子在指数变量上的乘积，为接触和对偶共用。重复因子也必须成立。
def M206 : Prop :=
  (∀ (k : ℕ) (b : Fin k → ℝ) (r : Fin k → ℕ) (p : ∀ i, Fin (r i) → ℝ),
    Function.Injective b → (∃ i j, p i j ≠ 0) →
    ZeroBound (fun x => ∑ i, expPot (b i) x * ∑ j, p i j * x^j.val)
      Set.univ ((∑ i, r i)-1)) ∧
  (∀ μ, PosMeasure μ → ∀ (a : List ℝ) (t : ℝ), t < 1 →
    diffFactors a (Laplace μ) t = ∫ s, (a.map (fun z => s-z)).prod * expPot s t ∂μ)

-- TASK M207 | 稠密节点凸包中的内点条件 | 3.1、3.2 | - | 普通 | 假定每个非平凡仿射组合的零点重数都有统一上界。若某方向都在平均点同一侧，平均值条件迫使所有支点为偶重零点，与支点数矛盾。再用连续性在稠密集合中选正方向见证，单位方向球面紧性给出有限子集。最后用分离定理得到通常内点，不能只给相对内点。
def M207 : Prop := ∀ (d : ℕ) (v : ℝ → EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) (D : Set ℝ),
  ContinuousOn v (Set.Ioi 0) → (∀ x : ℝ, 0 < x → DifferentiableAt ℝ v x) →
  μ Set.univ = 1 → μ (Set.Iic 0) = 0 → Integrable v μ → AtLeastNodes μ (d/2+1) →
  Set.Ioi (0:ℝ) ⊆ closure D → D ⊆ Set.Ioi 0 →
  (∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ b : ℝ,
      ZeroBound (fun t => ⟪u,v t⟫ + b) (Set.Ioi 0) d) →
  ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ D ∧
    (∫ t, v t ∂μ) ∈ interior (convexHull ℝ (v '' (S : Set ℝ)))

-- TASK M208 | 从内点出发的支撑超平面与有限求积 | 3.1、3.2 | - | 普通 | 取从指定端点经过均值的射线，在紧凸包中找最远点并取支撑超平面。均值在内部保证端点的系数严格为正。在支撑面内用仿射相关关系减去多余节点，得到至多 d 个其余正权节点。将支撑泛函归一化，明确它在指定端点严格为正，以便下游能排除无穷端质量。
def M208 : Prop := ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) (x m : EuclideanSpace ℝ (Fin d)),
  IsCompact S → x ∈ S → m ∈ interior (convexHull ℝ S) → x ≠ m →
  ∃ (k : ℕ) (p : Fin k → EuclideanSpace ℝ (Fin d)) (w : Fin k → ℝ)
    (a b : ℝ) (u : EuclideanSpace ℝ (Fin d)),
    k ≤ d ∧ 0 < a ∧ 0 < ⟪u,x⟫ + b ∧ (∀ y ∈ S, 0 ≤ ⟪u,y⟫ + b) ∧
    (∀ i, p i ∈ S ∧ 0 < w i ∧ ⟪u,p i⟫ + b = 0) ∧
    a + ∑ i, w i = 1 ∧ m = a • x + ∑ i, w i • p i

def mixture {k : ℕ} (w a : Fin k → ℝ) (t : ℝ) := ∑ j, w j * expPot (a j) t
def PositiveList {k : ℕ} (w a : Fin k → ℝ) : Prop :=
  0 < k ∧ Function.Injective a ∧ ∀ i, 0 < w i ∧ 0 < a i
def Contact (X : Points n) (f g : ℝ → ℝ) : Prop :=
  ∀ t ∈ InnerValues X, g t = f t ∧ deriv g t = deriv f t ∧
    iteratedDeriv 2 f t < iteratedDeriv 2 g t

-- TASK M209 | 内积节点的双重接触上界 | 3.1，支撑面选择节点 | M206,M207,M208,M202,M205 | 普通 | 在 τ 处归一化后用实际内积上的值与一阶导数组成接触向量，添零与无穷两个端点。支撑面给出至多 s 个正支点。把误差送入一次零因子与平方因子之积，由已有 2s 个接触重数逼出恰 s 个正支点，再用右端零点和负无穷的符号得到严格上界及二阶差。τ 等于一时仅要求相应积分存在。
def M209 : Prop := ∀ (n : ℕ) (X : Points n) μ (τ : ℝ),
  2 ≤ n → Configuration X → PosMeasure μ → MaxLt X τ → τ ≤ 1 →
  Integrable (fun s => expPot s τ) μ → AtLeastNodes μ ((InnerValues X).ncard+1) →
  ∃ (w a : Fin (InnerValues X).ncard → ℝ) (c : ℝ),
    PositiveList w a ∧ 0 < c ∧
    let U := fun t => c + mixture w a t
    Contact X (Laplace μ) U ∧ U τ = Laplace μ τ ∧
    ∀ t : ℝ, t < τ → t ∉ InnerValues X → Laplace μ t < U t

-- TASK M210 | 同一有限谱保持全部竞争比较 | 3.1，定理 3.1 | M209,M203 | 普通 | 对已有支点不多的原谱直接合并节点。支点较多时按端点积分有限与否选 τ，发散时取一条边就足以严格胜出的阈值。对所有竞争者共用同一组正权和指数，分别核对弱比较与严格比较。既要包括重合点，又要区别原谱恰有 s 个支点的情形，不能将原来的并列当作新谱仍然并列。
def M210 : Prop := ∀ (n : ℕ) (X : Points n) μ, 2 ≤ n → Configuration X → PosMeasure μ →
  ∃ (k : ℕ) (w a : Fin k → ℝ), PositiveList w a ∧ k ≤ (InnerValues X).ncard ∧
  (AtLeastNodes μ (InnerValues X).ncard → k = (InnerValues X).ncard) ∧
  ∀ Y : Points n, UnitPoints Y →
    (Extended μ X ≤ Extended μ Y → Energy (dot (mixture w a)) X ≤ Energy (dot (mixture w a)) Y) ∧
    (Extended μ X < Extended μ Y → Energy (dot (mixture w a)) X < Energy (dot (mixture w a)) Y)

-- TASK M211 | 有限谱归约与内积势换元 | 1.2、3.1 | M201,M203,M210 | 普通 | 将闭空间上的比较带回互异构型。把势中消去的常数按无序边数补回，核对给定 V 与内积势的极小者相同。再用有限谱保持定理得到 s 个节点的上界，反向用已审定的有限指数和导数公式。把任意正谱与原主定理中的存在量词衔接，不能同时假设某个固定势的全部极小者得以保持。
def M211 : Prop := FiniteReduction ∧
  ∀ (n : ℕ) (X : Points n), Realizable X ↔ ∃ f, Spectrum f ∧ Minimum (dot f) X

-- TASK M212 | 有限化后全部最低者的非退化性 | 3.1，非退化推论 | M209,M203,M126,M129,M101,M201,M202 | 普通 | 先证新的每个最低者仍是原势的最低者，接着从逐边非负差之和为零推出全体内积属于接触表。用有限个 Gram 矩阵得到有限多个全等类。二阶型相减消去一阶导，满秩下由完整边微分的核恰为转动得正定。原支点必须严格多于 s，原最低者的满秩条件不可漏掉。
def M212 : Prop := ∀ (n : ℕ) (X : Points n) μ, 2 ≤ n → Configuration X → PosMeasure μ →
  ClosedMin μ X → AtLeastNodes μ ((InnerValues X).ncard+1) →
  (∀ Y : Points n, ClosedMin μ Y → Configuration Y ∧ FullRank Y) →
  ∃ (w a : Fin (InnerValues X).ncard → ℝ), PositiveList w a ∧
    let f := mixture w a
    Minimum (dot f) X ∧ (shape '' {Y : Points n | Minimum (dot f) Y}).Finite ∧
    ∀ Y : Points n, Minimum (dot f) Y →
      ClosedMin μ Y ∧ InnerValues Y ⊆ InnerValues X ∧ Nondegenerate f Y

def RealizingNodes (X : Points n) : Set ℝ :=
  {s | ∃ μ, PosMeasure μ ∧ Minimum (dot (Laplace μ)) X ∧ s ∈ SupportPos μ}

-- TASK M213 | 汇集不同实现谱的支点 | 3.2，指定谱前的归约 | M203,M210 | 普通 | 从全部实现谱支点并集中选出互异的 s 项，各取一个实现谱。先证明相加后仍然实现 X，再用邻域正质量检验每个选定节点仍在支撑中。对合并后的谱应用恰好 s 个节点的比较保持结论。选中的原始节点在此步骤只用于保证数量，不能要求压缩后仍是原来这组节点。
def M213 : Prop := ∀ (n : ℕ) (X : Points n), 2 ≤ n → Configuration X →
  (∃ a : Fin (InnerValues X).ncard → ℝ, Function.Injective a ∧ ∀ i, a i ∈ RealizingNodes X) →
  ∃ w a : Fin (InnerValues X).ncard → ℝ, PositiveList w a ∧ Minimum (dot (mixture w a)) X

-- TASK M214 | 带预指定正节点的严格接触求积 | 3.2 | M205,M206,M207,M208 | 普通 | 以最小内积处的值归一，接触数据余下 2s−1 个坐标。从给定稠密集中删去指定组，选出包住目标内点的有限个点，先给指定组小正权，再用射线法把其余节点减到 2s−1 个。最后用旧节点的平方消去因子推得整个实轴上的严格上界，说明在一处也无新接触。
def M214 : Prop := ∀ (n : ℕ) (X : Points n), 2 ≤ n → Configuration X →
  ∀ (w a : Fin (InnerValues X).ncard → ℝ), PositiveList w a →
  ∀ (D : Set ℝ) (L : Finset ℝ), D ⊆ Set.Ioi 0 → Set.Ioi (0:ℝ) ⊆ closure D →
    (L : Set ℝ) ⊆ Set.Ioi 0 →
    ∃ (k : ℕ) (p b : Fin k → ℝ) (c : ℝ), PositiveList p b ∧ 0 < c ∧
      (L : Set ℝ) ⊆ Set.range b ∧ Set.range b \ (L : Set ℝ) ⊆ D ∧
      k ≤ L.card + 2 * (InnerValues X).ncard - 1 ∧
      Contact X (mixture w a) (fun t => c + mixture p b t) ∧
      ∀ t ∉ InnerValues X, mixture w a t < c + mixture p b t

-- TASK M215 | 稠密集指定指数的非退化实现 | 3.2，定理 3.2 | M213,M214,M126,M129,M128,M201 | 普通 | 先将全部谱支点并集的假设化成一个具有 s 个指数的实现谱，再应用带指定组的严格接触。由内积差的逐项非负性得全局极小，用曲率增加和满秩推出非退化。空的指定集合也必须覆盖，有理指数仅为稠密集的特例。计数只限制额外节点，不得把指定组算入上界。
def M215 : Prop := ∀ (n : ℕ) (X : Points n), (n = 7 ∨ n = 8) → Realizable X →
  (∃ z : Fin (InnerValues X).ncard → ℝ, Function.Injective z ∧ ∀ i, z i ∈ RealizingNodes X) →
  ∀ (D : Set ℝ) (L : Finset ℝ), D ⊆ Set.Ioi 0 → Set.Ioi (0:ℝ) ⊆ closure D →
  (L : Set ℝ) ⊆ Set.Ioi 0 →
  ∃ (k : ℕ) (p b : Fin k → ℝ), PositiveList p b ∧ (L : Set ℝ) ⊆ Set.range b ∧
    Set.range b \ (L : Set ℝ) ⊆ D ∧ k ≤ L.card + 2*(InnerValues X).ncard - 1 ∧
    Minimum (dot (mixture p b)) X ∧ Nondegenerate (mixture p b) X

def ProbOn {Z : Type} [MeasurableSpace Z] (K : Set Z) (π : Measure Z) : Prop :=
  π Set.univ = 1 ∧ π (Kᶜ) = 0
def gap (X Y : Points n) (s : ℝ) :=
  Energy (dot (expPot s)) X - Energy (dot (expPot s)) Y

-- TASK M216 | 共存、实现谱的面与两支点区间 | 3.3 | M203 | 普通 | 将混合势的点对比较写成关于权重的仿射不等式，证明固定 X 的可行权重是闭区间或空集，竞争者与之并列的条件定义一个面。重点处理斜率零、端点权重以及不同竞争者可取等。交集允许不可数多条不等式，不能只验证某个网格中的竞争构型。
def M216 : Prop := ∀ (n : ℕ) (X : Points n) (a b : ℝ), Configuration X → 0 < a → 0 < b →
  let f := fun w t => (1-w) * expPot a t + w * expPot b t
  let S := {w : ℝ | w ∈ Set.Icc (0:ℝ) 1 ∧ Minimum (dot (f w)) X}
  (S = ∅ ∨ ∃ l u : ℝ, l ≤ u ∧ S = Set.Icc l u) ∧
  ∀ Y : Points n, ∀ p ∈ S, ∀ q ∈ S, ∀ w ∈ Set.Ioo (0:ℝ) 1,
    Minimum (dot (f ((1-w)*p+w*q))) Y → Minimum (dot (f p)) Y ∧ Minimum (dot (f q)) Y

-- TASK M217 | 同时满足任意多条积分下界 | 3.3 | - | 普通 | 在紧度量空间上的概率测度中用弱紧性把无限约束化到任意有限子族。对有限子族，把连续函数值的向量取凸包，用严格分离得到非负法向量并归一。反向把有限平均的下界传回概率测度。指标集不要求紧或可数，符号和等号须与下游极小极大公式一致。
def M217 : Prop := ∀ (Z : Type) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (K : Set Z) (ι : Type) (A : ι → Z → ℝ) (c : ℝ),
    IsCompact K → K.Nonempty → (∀ i, Continuous (A i)) →
    ((∃ π : Measure Z, ProbOn K π ∧ ∀ i, c ≤ ∫ z, A i z ∂π) ↔
      ∀ (k : ℕ) (j : Fin k → ι) (p : Fin k → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        ∃ z ∈ K, c ≤ ∑ i, p i * A (j i) z)

-- TASK M218 | 力的正截断线性展开与驻点必要条件 | 3.4 | M201,M202 | 普通 | 在给定的内积表及负一端点上对力函数分段线性插值。初值、首斜率及连续相邻斜率之差皆严格为正，重复节点可均分系数，不起作用的列另配正数。导出对任意有限表的正系数表示，随后可将驻点线性方程代入。此结论不允许反推有完全单调势实现给定力值。
def M218 : Prop := ∀ f, Spectrum f → ∀ (k : ℕ) (t : Fin k → ℝ),
  (∀ i, t i ∈ Set.Ico (-1:ℝ) 1) → ∃ (a b : ℝ) (c : Fin k → ℝ),
  0 < a ∧ 0 < b ∧ (∀ i, 0 < c i) ∧
  ∀ i, deriv f (t i) = a + b * (1+t i) + ∑ j, c j * max 0 (t i-t j)

def momentCone (l r : ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ,
    let H := a^2*m 0 + 2*a*b*m 1 + b^2*m 2
    let K := a^2*m 1 + 2*a*b*m 2 + b^2*m 3
    l*H ≤ K ∧ K ≤ r*H

-- TASK M219 | 闭区间零至三阶矩的两节点表示 | 3.4 | - | 普通 | 对一次多项式的平方分别乘 z−l 和 r−z 得两个二次型条件。反向在第一个矩阵的零空间取商，由夹逼说明另一个矩阵也消去零空间。表示压缩乘法算子，按特征值给出两个节点和非负权重，核对四个矩。包括两矩阵退化与零质量情形，以便区间被拆分后仍可用。
def M219 : Prop := ∀ (l r : ℝ) (m : ℕ → ℝ), l < r →
  (momentCone l r m ↔ ∃ (x y a b : ℝ), x ∈ Set.Icc l r ∧ y ∈ Set.Icc l r ∧
    0 ≤ a ∧ 0 ≤ b ∧ ∀ k : ℕ, k ≤ 3 → m k = a*x^k + b*y^k)

-- TASK M220 | 用三次截断幂同时保存能量与前两阶导 | 3.4 | M201,M202,M219 | 普通 | 对给定有限表在负一处 Taylor 展开到三阶，把余项写成三次截断幂积分。按全部节点分段，每段使用两节点矩表示。节点处二阶导数仍连续，故同一套权重可同时还原函数、导数及二阶导数。应用时将全部竞争者的边也放入表中，以完整切向量空间检验曲率。
def M220 : Prop := ∀ f, Spectrum f → ∀ T : Finset ℝ,
  (∀ t ∈ T, t ∈ Set.Ico (-1:ℝ) 1) →
  ∃ (k : ℕ) (w z : Fin k → ℝ) (a b c d : ℝ), k ≤ 2*(T.card+1) ∧
    0 < b ∧ 0 < c ∧ 0 < d ∧ (∀ i, 0 ≤ w i ∧ z i ∈ Set.Ico (-1:ℝ) 1) ∧
    let g := fun t : ℝ => a + b*(1+t) + c*(1+t)^2 + d*(1+t)^3 +
      ∑ i, w i * (max 0 (t-z i))^3
    ∀ t ∈ T, ∀ j : ℕ, j ≤ 2 → iteratedDeriv j g t = iteratedDeriv j f t

def CompactRivals (K : Set (Points n)) : Prop := IsCompact K ∧ K.Nonempty ∧ ∀ Y ∈ K, UnitPoints Y
def Game (X : Points n) (K : Set (Points n)) (I : Set ℝ) (v : ℝ) : Prop :=
  (∃ σ : Measure ℝ, ProbOn I σ ∧ ∀ Y ∈ K, (∫ s, Real.exp (-s) * gap X Y s ∂σ) ≤ v) ∧
  (∃ π : Measure (Points n), ProbOn K π ∧ ∀ s ∈ I, v ≤ Real.exp (-s) * ∫ Y, gap X Y s ∂π)
def RivalAverage (X : Points n) (K : Set (Points n)) (I : Set ℝ) (m : ℕ) (v : ℝ) : Prop :=
  ∃ (k : ℕ) (Y : Fin k → Points n) (p : Fin k → ℝ), k ≤ m ∧
    (∀ i, 0 < p i ∧ Y i ∈ K) ∧ (∑ i, p i) = 1 ∧
    ∀ s ∈ I, v * Real.exp s ≤ ∑ i, p i * gap X (Y i) s
def StrictWin (X : Points n) (K : Set (Points n)) (I : Set ℝ) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (w a : Fin k → ℝ), PositiveList w a ∧ k ≤ m ∧ (∀ i, a i ∈ I) ∧
    ∀ Y ∈ K, Energy (dot (mixture w a)) X < Energy (dot (mixture w a)) Y

-- TASK M221 | 指数区间的鞍点及最优值 | 3.5.1，引理 3.3 | M217 | 普通 | 同时保留两方概率测度的实质不等式，一侧在全部竞争者上取上界，另一侧在全部指数上取下界。利用紧性取得两个最优值，交换积分证明弱对偶，再由有限分离排除间隙。证明最优值唯一，并保留 e 的负指数归一化，避免后续支撑点计数时错用未归一化的值。
def M221 : Prop := ∀ (n : ℕ) (X : Points n) K (a b : ℝ), Configuration X →
  CompactRivals K → 0 < a → a < b → ∃! v, Game X K (Set.Icc a b) v

-- TASK M222 | 非负鞍值的竞争者压缩 | 3.5.2，定理 3.5 前半 | M205,M206,M228,M221 | 普通 | 取可行测度的极点，用松弛函数的零点和导数约束限制支撑。分恒等零与非恒等零，后者用实根算子的重数计数。正值时保留 2s 的界，零值时利用零指数处额外的等式节约一个节点。反向从紧区间上严格为正的有限平均取得统一正余量。
def M222 : Prop := ∀ (n : ℕ) (X : Points n) K (a b v : ℝ), 2 ≤ n → Configuration X →
  CompactRivals K → 0 < a → a < b → Game X K (Set.Icc a b) v →
  (0 < v → RivalAverage X K (Set.Icc a b) (2*(InnerValues X).ncard) v) ∧
  (v = 0 → RivalAverage X K (Set.Icc a b) (2*(InnerValues X).ncard-1) 0) ∧
  ((∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ RivalAverage X K (Set.Icc a b) k δ) → 0 < v)

-- TASK M223 | 负鞍值时原始最优谱的支撑 | 3.5.2，定理 3.5 后半 | M205,M206,M228,M221 | 普通 | 对负值情形用对偶方的松弛函数约束每一个最优原始谱，不能只给出一条选定的稀疏谱。将端点简单根和内部偶重根分别计数，得到至多 s 个支点。用严格负号和归一化的逆变换恢复一个在整个紧竞争集上严格取胜的有限混合。
def M223 : Prop := ∀ (n : ℕ) (X : Points n) K (a b v : ℝ), 2 ≤ n → Configuration X →
  CompactRivals K → 0 < a → a < b → Game X K (Set.Icc a b) v → v < 0 →
  StrictWin X K (Set.Icc a b) (InnerValues X).ncard ∧
  ∀ σ : Measure ℝ, ProbOn (Set.Icc a b) σ →
    (∀ Y ∈ K, (∫ s, Real.exp (-s) * gap X Y s ∂σ) ≤ v) →
    ¬ AtLeastNodes σ ((InnerValues X).ncard + 1)

-- TASK M224 | 全正半轴的平均竞争者与最高节点 | 3.5.3 | M210,M217 | 普通 | 若没有稀疏谱能严格胜过整个紧集，先由有限化排除任何有限混合严格胜过，再用概率分离得到全部正指数上的同一个平均。若某些边大于目标的最大内积，则存在正间隔和正质量，指数趋无穷时发生矛盾。将概率限制到每条边都满足上界的闭子集，这为半轴压缩提供统一的紧域。
def M224 : Prop := ∀ (n : ℕ) (X : Points n) K, 2 ≤ n → Configuration X → CompactRivals K →
  ¬ StrictWin X K (Set.Ioi 0) (InnerValues X).ncard →
  ∃ π : Measure (Points n), ProbOn (K ∩ {Y | MaxLe Y (maxDot X)}) π ∧
    ∀ s : ℝ, 0 < s → 0 ≤ ∫ Y, gap X Y s ∂π

-- TASK M225 | 有限区间上的统一竞争者数 | 3.5.3 | M205,M206,M228 | 普通 | 在已限制最大边的紧域内选择满足所有不等式的极点，若平均边测度恰等则直接用 s 个构型。否则对最高目标节点仅取一次因子，利用零指数处的恒等式将总零点重数限制为 2s−1。再用有限个接触条件的测度扰动证明支撑数上界，务必让它与截断右端无关。
def M225 : Prop := ∀ (n : ℕ) (X : Points n) K (T : ℝ), 2 ≤ n → Configuration X →
  CompactRivals K → (∀ Y ∈ K, MaxLe Y (maxDot X)) → 0 < T →
  (∃ π : Measure (Points n), ProbOn K π ∧ ∀ s ∈ Set.Icc 0 T, 0 ≤ ∫ Y, gap X Y s ∂π) →
  RivalAverage X K (Set.Icc 0 T) (2*(InnerValues X).ncard - 1) 0

-- TASK M226 | 全正半轴严格竞争的择一结论 | 3.5.3，定理 3.6 | M224,M225 | 普通 | 逐次把右端扩到无穷，以零权补齐支点，用构型与权重组成的紧乘积取得同一收敛子列。固定任一正指数后最终都在截断域中，故不等式可传到极限，最后删去零权。由有限正权叠加证明两种选择不可能同时发生。允许紧集中含 X，也允许全部竞争者与 X 并列。
def M226 : Prop := ∀ (n : ℕ) (X : Points n) K, 2 ≤ n → Configuration X → CompactRivals K →
  (StrictWin X K (Set.Ioi 0) (InnerValues X).ncard ↔
    ¬ RivalAverage X K (Set.Ioi 0) (2*(InnerValues X).ncard - 1) 0)

def HalfSet : Set (Points 8) :=
  {Y | UnitPoints Y ∧ ∃ (u : E) (σ : Equiv.Perm (Fin 8)), ‖u‖ = 1 ∧
    ∀ i, halfTurn u (Y i) = Y (σ i)}

-- TASK M227 | 八点半转紧集与严格竞争 | 11.2 | M204,M210,M211,M226,M903,M105,M201,M203 | 普通 | 允许半转竞争者重合，用单位轴紧性和有限个置换证明紧性。对严格胜过它的有限谱取闭域最低者，反向用分离、严格能量间隔和有限化。调用已组合的非平凡分类与半转等价。这里要求某个势的全部最低者都无对称，不能把与半转构型并列的一个平凡群最低者当作严格见证。
def M227 : Prop :=
  CompactRivals HalfSet ∧
  ((∃ V, Admissible V ∧ ∀ X : Points 8, Minimum (chord V) X → Trivial X) ↔
    ∃ X : Points 8, Configuration X ∧ StrictWin X HalfSet (Set.Ioi 0) (InnerValues X).ncard)

def weightedLaplace (μ : Measure ℝ) (a : List ℝ) (s : ℝ) : ℝ :=
  ∫ t, (a.map (fun z => t-z)).prod * expPot t s ∂μ

-- TASK M228 | 紧支集有符号测度的零点界 | 3.5，引理 3.4 | M205 | 普通 | 把有限有符号测度表示为两个有限正测度之差。紧支集使得在指数变量的每个有界区间上，各阶导数均被可积常数控制。逐次把一阶算子移入积分，得到列表所给实根的乘积，包括重根。负号情形对差的相反数应用同一结论。首项系数非零的常数因子不影响零点和重数。
def M228 : Prop := ∀ (μ ν : Measure ℝ) (a : List ℝ),
  IsFiniteMeasure μ → IsFiniteMeasure ν → μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
  ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
  let g := fun s => Laplace μ s - Laplace ν s
  let w := fun s => weightedLaplace μ a s - weightedLaplace ν a s
  diffFactors a g = w ∧
    ((∀ s, 0 < w s) ∨ (∀ s, w s < 0) → ZeroBound g Set.univ a.length)

end Sphere.Tasks
