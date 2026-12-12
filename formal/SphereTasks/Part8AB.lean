import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import SphereTasks.Part2
import SphereTasks.Part3
import SphereTasks.Part7

noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere.Tasks

open scoped Topology
variable {n : ℕ}

abbrev VecD (d : ℕ) := EuclideanSpace ℝ (Fin d)
def SimplexAt {d : ℕ} (A : Fin (d+1) → VecD d) : Prop :=
  (∀ i, ‖A i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪A i,A j⟫ = -1/(d:ℝ)

-- TASK M801 | 正单纯形施加的径向力 | A.1 | M201,M202 | 普通 | 将单纯形对一个外点的力写成顶点的线性组合。利用紧框架恒等式及顶点的唯一线性关系推出所有内积都满足同一个仿射交点方程。严格凸性限制至多两个值，和与平方和给出其重数决定的精确根式。外点不能与顶点重合，因此正根重数不能为一。
def M801 : Prop := ∀ (d : ℕ) (A : Fin (d+1) → VecD d) (x : VecD d) f,
  2 ≤ d → SimplexAt A → ‖x‖ = 1 → x ∉ Set.range A → Spectrum f →
  (∃ c : ℝ, (∑ i, deriv f ⟪A i,x⟫ • A i) = c • x) →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ d ∧ ∀ i, ⟪A i,x⟫ = Real.sqrt (((d:ℝ)+1-k)/(d*k:ℝ)) ∨
      ⟪A i,x⟫ = -Real.sqrt ((k:ℝ)/(d*((d:ℝ)+1-k)))

def HasSimplexBlock (X : Points n) (f : ℝ → ℝ) : Prop :=
  ∃ A : Fin 4 → E, SimplexAt (d := 3) A ∧ Set.range A ⊆ Set.range X ∧
    ∀ x ∈ Set.range X \ Set.range A,
      ∃ c : ℝ, (∑ i, deriv f ⟪A i,x⟫ • A i) = c • x
def twistedCube (t : ℝ) : Points 8 := fun i =>
  polar (if i.val < 4 then 1/Real.sqrt 3 else -1/Real.sqrt 3)
    (i.val * (Real.pi/2) + if i.val < 4 then 0 else t)

-- TASK M802 | 内部平衡补集与立方体的不稳定性 | A.1 | M801,M126,M201,M202 | 普通 | 在三维用上一步把补集限制到六个轴端和四个反顶点，利用单纯形顶点的切向力条件证明各轴占用数相同。分别枚举补集有三点和四点的可能性。对剩下的立方体使两正方形相对转动，由力导数在对称区间的严格凸性推出能量二阶导数严格负。
def M802 : Prop := ∀ f, Spectrum f →
  (∀ X : Points 7, Configuration X → Stationary f X → ¬ HasSimplexBlock X f) ∧
  (∀ X : Points 8, Configuration X → Stationary f X → HasSimplexBlock X f →
    shape X = shape (twistedCube 0)) ∧
  iteratedDeriv 2 (fun t => Energy (dot f) (twistedCube t)) 0 < 0

open Classical in
def countAtLeast (X : Points n) (t : ℝ) : ℕ :=
  ∑ i : Fin n, (Finset.univ.filter (fun j => i < j ∧ t ≤ ⟪X i,X j⟫)).card

-- TASK M803 | 两节点三次求积与大内积重数 | A.2 | M121,M122,M407 | 普通 | 用给定的前四个矩求出与常数和一次式正交的二次多项式，求两根和正权重。对任意四次以上的移位幂在两根上作 Hermite 插值。证明余项在两根以外非负且在大根右侧非减，从而每条超过给定阈值的边至少增加一份余量。插值多项式的四个系数须在同一次量化中确定。
def M803 : Prop := ∀ k : ℕ, 4 ≤ k →
  let r := (-3-Real.sqrt 33)/12
  let s := (-3+Real.sqrt 33)/12
  let w := (28*s+4)/(s-r)
  let F := fun t : ℝ => (1+t)^k
  ∃ a b c d : ℝ,
    let P := fun t : ℝ => a+b*t+c*t^2+d*t^3
    (∀ t ∈ ({r,s} : Set ℝ), P t = F t ∧ deriv P t = deriv F t) ∧
    ∀ X : Points 8, Configuration X → ∀ u ∈ Set.Ioc s 1,
      w*F r + (28-w)*F s + (countAtLeast X u : ℝ)*(F u-P u) ≤ shiftSum X k

def HasAxisHalf (X : Points n) : Prop :=
  ∃ u : E, ‖u‖ = 1 ∧ Preserves X (halfTurn u)
def HasS4 (X : Points 8) : Prop :=
  ∃ Q : O, Preserves (fun i => Q (X i)) (turn (Real.pi/2) 1 (-1))
def mirrorCount (X : Points n) (m : ℕ) :=
  ∃ u, Mirror X u ∧ (fixed X u).ncard = m
def tau7 := (5-Real.sqrt 17)/4
def P7bound (X : Points 7) := HasAxisHalf X ∨ mirrorCount X 1
def P8bound (X : Points 8) := HasS4 X ∨ mirrorCount X 4

-- TASK M804 | 七点半转和一固定点镜面的最优编码 | A.3，命题 A.1 七点 | M101 | 普通 | 半转情形先确定轴上点和三个高度的约束。反射情形用三个投影的角间隔及法向高度比较。两种证明均要跟踪每项等号并给出同一最优全等类。用群作用验证该代表同时具备两种对称性，完整群和轨道分拆取指定值，不以能量最优性作为前提。
def M804 : Prop := ∃ P : Points 7, Configuration P ∧ MaxEq P tau7 ∧ HasAxisHalf P ∧
  mirrorCount P 1 ∧ HasType P C2v [1,2,4] ∧
  ∀ X : Points 7, Configuration X → P7bound X → MaxLe X tau7 → shape X = shape P

-- TASK M805 | 八点旋转反射和四固定点镜面的最优编码 | A.3，命题 A.1 八点 | M101 | 普通 | 四重旋转反射的两个轨道可用高度与相位描述，按内积上界逼出相对方向。四固定点时改用圆周间隔和投影限制，把等号化为同一高度解。需要证明参照恰含所列的两类操作及两个四点轨道，并由所有约束同时取等确定唯一性。检查 q 为根式端点。
def M805 : Prop := ∃ P : Points 8, Configuration P ∧ MaxEq P jointQ ∧ HasS4 P ∧
  mirrorCount P 4 ∧ HasType P D2d [4,4] ∧
  ∀ X : Points 8, Configuration X → P8bound X → MaxLe X jointQ → shape X = shape P

def refA7 : Points 7 := fun i =>
  if i.val = 0 then xyz 0 0 1 else
    polar (if i.val ≤ 3 then 21/100 else -86/125)
      (((i.val-1:ℕ) : ℝ)*(2*Real.pi/3) + if i.val ≤ 3 then 0 else Real.pi/3)
def mixedA (r η H t : ℝ) := Real.exp ((t-r)/2) + η*Real.exp (2*H*(t-r))
def marginA (X : Points n) (r : ℝ) (f : ℝ → ℝ) : ℝ :=
  let p := (Nat.choose n 2 : ℝ)
  f r + (p-1)*f ((-(n:ℝ)/2-r)/(p-1)) - Energy (dot f) X

-- TASK M806 | 两种参照构型的严格能量余量 | A.3，D.3 | - | 普通 | 参照 cert/exclude/packing.py 的有理算法。直接核对七点交错三角环和八点反棱柱的全部内积重数。以平方检查根式，以正项 Taylor 和倒数给出上界，并在混合势的 Jensen 端给出下界。这里只需四个标量不等式和参照合法性，保留严格符号，不需要整域枚举。
def M806 : Prop :=
  let r := (2192:ℝ)/10000
  let s := (280776:ℝ)/1000000
  Configuration refA7 ∧ Configuration (antiprism sqMin) ∧ MaxLt refA7 r ∧
  MaxLt (antiprism sqMin) s ∧
  Energy (dot (fun t => expPot 275 (t-r))) refA7 < 995812/1000000 ∧
  Energy (dot (fun t => expPot 142 (t-s))) (antiprism sqMin) < 993370/1000000 ∧
  2076469/100000000 < marginA refA7 r (mixedA r (1/2) 275) ∧
  33328097/100000000 < marginA (antiprism sqMin) s (mixedA s 1 142)

-- TASK M807 | 高指数支撑与混合势的统一排除 | A.3，推论 A.2 | M804,M805,M806,M202,M829 | 普通 | 在已知几何下界上保留一个超过阈值的内积，按指数单调性把高指数端点的参照估计延拓到整条半轴。对正测度积分得到严格比较。对跨越阈值的混合势改用剩余边内积和的 Jensen 下界，不可单凭高指数支点存在推出结论。
def M807 : Prop :=
  (∀ X : Points 7, Configuration X → P7bound X →
    (∀ μ, PosMeasure μ → μ (Set.Iio 275) = 0 → ¬ Minimum (dot (Laplace μ)) X) ∧
    ¬ Minimum (dot (mixedA (2192/10000) (1/2) 275)) X) ∧
  (∀ X : Points 8, Configuration X → P8bound X →
    (∀ μ, PosMeasure μ → μ (Set.Iio 142) = 0 → ¬ Minimum (dot (Laplace μ)) X) ∧
    ¬ Minimum (dot (mixedA (280776/1000000) 1 142)) X)

-- TASK M808 | 双角投影的闭圆盘消元 | A.4 | - | 普通 | 给三个在闭半圆上的双角向量和圆盘中的任一点，沿与三者内积均非正的非零方向移动到圆周。先以紧性或二次方程确定边界时刻，再逐项证明内积不增。检查三个向量落在半圆端点或共线时的情形。此几何推论对所有逐项非减的代价和内积上界都可使用。
def M808 : Prop := ∀ (u : Fin 3 → VecD 2) (v d : VecD 2), ‖v‖ ≤ 1 → d ≠ 0 →
  (∀ i, ⟪u i,d⟫ ≤ 0) → ∃ w : VecD 2, ‖w‖ = 1 ∧ ∀ i, ⟪u i,w⟫ ≤ ⟪u i,v⟫

def conformalPoint (c : ℝ) (b x : E) :=
  (c + ⟪b,x⟫)⁻¹ • (b + x + (⟪b,x⟫/(1+c)) • b)
def conformalEnergy (X : Points 7) (c : ℝ) (b : E) : ℝ :=
  ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    (c+⟪b,X i⟫)*(c+⟪b,X j⟫)/(1-⟪X i,X j⟫)

-- TASK M809 | 逆平方势的共形坐标与二次型 | A.4 | - | 普通 | 将球面点补上首坐标一并作 Lorentz 变换，证归一化分母严格为正，得到变换后内积与原内积的比例。展开单弦能量差为平方和，反足情形单独处理。对二十一个无序点对求和，证明二次型在任意方向上的下界以及单位双曲面上的实际能量等式。
def M809 : Prop := ∀ X : Points 7, Configuration X →
  (∀ (c : ℝ) (b : E), 21/2*(c^2-‖b‖^2) ≤ conformalEnergy X c b) ∧
  ∀ (c : ℝ) (b : E), 0 < c → c^2-‖b‖^2 = 1 →
    let Y := fun i => conformalPoint c b (X i)
    Configuration Y ∧ Energy (dot (fun t => 1/(1-t))) Y = conformalEnergy X c b

-- TASK M810 | 非负余量给出的边定位 | A.4 | - | 普通 | 以一个统一的非负函数逐边分配余量，先从能量上界与扣除余量后的下界得总余量预算。每条带外边都必须消耗超过预算的量，故所有边都在给定集合内。下游可据此给出统一余量下的条数界。若带有重叠，下游要先逐点验证各份余量之和可由同一个函数控制。
def M810 : Prop := ∀ (n : ℕ) (X : Points n) (f p : ℝ → ℝ) (S : Set ℝ) (B ε : ℝ),
  (∀ t ∈ InnerValues X, 0 ≤ p t) → (∀ t ∈ InnerValues X, t ∉ S → ε < p t) →
  Energy (dot f) X ≤ B → B-ε ≤ Energy (dot f) X - Energy (dot p) X →
  InnerValues X ⊆ S

def designArc (v : ℝ) : Points 7 :=
  let p := fun j : ℕ =>
    let a := Real.pi + 2*Real.arctan v + j*(2*Real.pi/3)
    let x := (-1+Real.sqrt 14*Real.cos a)/6
    let y := Real.sqrt 7*Real.sin a/3
    pairPoint x y
  let back := fun j => reflection mirrorNormal (p j)
  ![xyz 1 0 0,p 0,back 0,p 1,back 1,p 2,back 2]

def truncSq (X : Points 7) (u : ℝ) := Energy (dot (fun t => (max 0 (t-u))^2)) X
def arcRange (v : ℝ) := v ∈ Set.Icc (0:ℝ) (1/Real.sqrt 3)

-- TASK M811 | 单固定点七点二设计的全部参数 | B.1 | M101,M320 | 普通 | 固定镜面和固定点，先扣去三个平面投影的平均值。二阶矩给标准化后的两行正交且都在常向量的正交补中。识别等边三角形后恢复伸缩和平移，用循环重标与反射限制到闭角区间。验证所有高度都为实数且不同投影不会碰撞。核对零端与 reference7 是同一个几何形状。
def M811 : Prop :=
  (∀ X : Points 7, Configuration X → mirrorCount X 1 →
    (IsDesign2 X ↔ ∃ v, arcRange v ∧ shape X = shape (designArc v))) ∧
  (∀ v, arcRange v → Configuration (designArc v) ∧ IsDesign2 (designArc v)) ∧
  shape (designArc 0) = shape reference7

-- TASK M812 | 基准点邻域的截断平方比较 | B.1，D.7 | M811 | 大数值 | 使用 cert/restrictions/verify_cs7.py 对零端的有理参数片作区间求导。上尾跨越活动边界时把零也作为二阶导候选，低阈值改用完整二次和给出的反向下尾。以偶性和一阶导绝对连续性积分，保留 v 等于零时的等号。交付覆盖实数阈值的弱比较，不交付区间树。
def M812 : Prop := ∀ v ∈ Set.Icc (0:ℝ) (1/50), ∀ u, truncSq (designArc 0) u ≤ truncSq (designArc v) u

-- TASK M813 | 远离基准点的截断平方比较 | B.1，D.7 | M811 | 大数值 | 参考 cert/restrictions/verify_cs7.py，在 v 从 1/50 到根式端点之间取实际边下界和参照边上界。对阈值按断点划分，在每段检查二次式两端与可能的内部顶点。低端走下尾公式，高端用参照和消失，确保阈值覆盖全实轴。实际交付不绑定搜索程序的二分次数。
def M813 : Prop := ∀ v ∈ Set.Icc (1/50:ℝ) (1/Real.sqrt 3), ∀ u,
  truncSq (designArc 0) u ≤ truncSq (designArc v) u

-- TASK M814 | 设计弧的能量差和严格二阶项 | B.1，定理 B.1 | M811,M812,M813,M403,M121,M122 | 普通 | 先从补构型或直接参数展开得到三阶矩差严格正和零端正的二次项。再把截断平方比较代入三阶 Taylor 积分式，常数至二阶消去，得到对三阶导任意统一正下界的估计。零端曲率另在统一邻域中处理，以免把逐点严格比较误作导数严格。
def M814 : Prop :=
  (∀ v, arcRange v → ∀ u, truncSq (designArc 0) u ≤ truncSq (designArc v) u) ∧
  (∀ f : ℝ → ℝ, ContDiff ℝ 3 f → ∀ (c v : ℝ), 0 < c →
    (∀ t ∈ Set.Icc (-1:ℝ) 1, c ≤ iteratedDeriv 3 f t) → arcRange v → 0 < v →
    0 < moment (designArc v) 3 - moment (designArc 0) 3 ∧
    c/6 * (moment (designArc v) 3 - moment (designArc 0) 3) ≤
      Energy (dot f) (designArc v) - Energy (dot f) (designArc 0)) ∧
  ∀ f : ℝ → ℝ, ContDiff ℝ 3 f → (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < iteratedDeriv 3 f t) →
    0 < iteratedDeriv 2 (fun v => Energy (dot f) (designArc v)) 0

def mirrorPenalty (f : ℝ → ℝ) (a b : ℝ) (X : Points 7) :=
  Energy (dot f) X + a/2 * ‖∑ i, X i‖^2 + b/2 * frameError X

-- TASK M815 | 两种矩罚项下的第二镜面 | B.2 | M811,M814,M513,M514,M110,M201,M202 | 普通 | 先用参照构型和紧性将受限最低者定位到零端。以投影共同平移和中心化二阶矩变形证明五个矩坐标独立。将对称作用保留在局部截面上，应用多阶罚项的局部唯一性获得第二镜面和完整群。两个大系数可独立增大，不能偷偷限制其比值。
def M815 : Prop := ∀ f, (∃ k, FiniteSpectrum f k) → ∃ L : ℝ, 0 < L ∧
  ∀ a b : ℝ, L < a → L < b → ∀ X : Points 7, Configuration X → mirrorCount X 1 →
    (∀ Y : Points 7, Configuration Y → mirrorCount Y 1 →
      mirrorPenalty f a b X ≤ mirrorPenalty f a b Y) → HasType X C2v [1,2,4]

def equiHeight (X : Points n) (u : E) : Prop :=
  ∃ h : ℝ, 0 < h ∧ ∀ i, ⟪X i,u⟫ = 0 ∨ |⟪X i,u⟫| = h

-- TASK M816 | 中心化等高七点的附加反射 | B.3 | M201,M202 | 普通 | 将投影间三个内积的和固定，用投影 Gram 行列式为零给第二个约束。三个值全异时验证两个约束的梯度独立，以正定二阶主块重构邻近投影，比较相邻割线斜率得到矛盾。两个值相等时用交换重构平面反射。只要求原反射、中心化与同一等高约束下的驻定。
def M816 : Prop := ∀ f, Spectrum f → ∀ (X : Points 7) u, Configuration X → Centered X →
  Mirror X u → (fixed X u).ncard = 1 → equiHeight X u →
  (∀ γ : ℝ → Points 7, γ 0 = X → DifferentiableAt ℝ γ 0 →
    (∀ᶠ t in 𝓝 (0:ℝ), Configuration (γ t) ∧ Centered (γ t) ∧ Mirror (γ t) u ∧
       ∀ i, ⟪γ t i,u⟫ = ⟪X i,u⟫) →
    HasDerivAt (fun t => Energy (dot f) (γ t)) 0 0) → ∃ v, Perpendicular X u v

-- TASK M817 | 八点等高镜像对的质心下界 | B.3，D.7 | - | 普通 | 把三对投影的内积限制转成共同半径与夹角约束，计算投影和的最小可能长度。用两个固定点的合向量作最有利抵消，保留根式下界。可对照 cert/restrictions/check47.py 中根式比较，最终用平方验证正性，不需要对角度空间作搜索。
def M817 : Prop := ∀ (X : Points 8) u, Configuration X → Mirror X u →
  (fixed X u).ncard = 2 → equiHeight X u → MaxLe X (1/3) →
  (2*Real.sqrt 2+Real.sqrt 5-5)/Real.sqrt 3 ≤ ‖∑ i, X i‖

def FamilyMin (f : ℝ → ℝ) (q : ℝ) : Prop :=
  q ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ s ∈ Set.Ioo (0:ℝ) 1,
    Energy (dot f) (antiprism q) ≤ Energy (dot f) (antiprism s)
def swapHalf (i : Fin 8) : Fin 8 := ⟨4*(i.val/4)+(i.val+2)%4, by omega⟩
def OddVelocity (v : Points 8) := ∀ i, v (swapHalf i) = -halfTurn (xyz 0 0 1) (v i)

-- TASK M818 | 正方反棱柱半转奇方向的曲率 | B.4 | M125,M446,M201,M202 | 普通 | 按八个方位重排共同定义中的两层标号，计算大圆二阶型的奇 Fourier 块。使用族内驻点等式消去一次力项，将旋转方向剔除。小次数可参考原文的有限有理区间计算，大次数用统一矩阵下界。当前命题只要求半转奇速度上的严格正定，不要求所有偶方向正定。
def M818 : Prop := ∀ f q, (∃ k, FiniteSpectrum f k) → FamilyMin f q →
  ∀ v, Tangent (antiprism q) v → OddVelocity v → ¬ Rotational (antiprism q) v →
    0 < secondVar f (antiprism q) v

-- TASK M819 | 正方反棱柱邻域的驻点保留主轴半转 | B.4，定理 B.2 | M818,M130,M446,M201 | 普通 | 对半转等变截面上的奇变量方程使用隐函数定理。偶参数变化时奇变量为零恒给一解，局部唯一性强制保留半转。按固定标号置换刻画原主轴，不只要求某一未知半转。另用极限镜面的固定点数排除四个二点轨道。势的二阶邻域仅需控制实际内积所在紧区间。
def M819 : Prop := ∀ f q, (∃ k, FiniteSpectrum f k) → FamilyMin f q →
  ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → ℝ, ContDiff ℝ 2 g →
    (∀ k : ℕ, k ≤ 2 → ∀ t ∈ Set.Icc (-1:ℝ) (1/2), |iteratedDeriv k g t - iteratedDeriv k f t| < δ) →
    ∀ X : Points 8, Configuration X → dist X (antiprism q) < δ → Stationary g X →
      (∃ u : E, ‖u‖ = 1 ∧ ∀ i, halfTurn u (X i) = X (swapHalf i)) ∧
      ¬ HasType X C2v [2,2,2,2]

def anglePath (s : ℝ) : Points 8 :=
  let r : ℝ := 19/25
  let b : ℝ := 99/250
  let d : ℝ := 199/500
  ![turn s 1 1 (xyz r (rimRadius r) 0),turn s 1 1 (xyz r (-rimRadius r) 0),
    xyz (-b) (rimRadius b) 0,xyz (-b) (-rimRadius b) 0,
    pairPoint (-r) 0,pairBack (-r) 0,turn (-r*s/d) 1 1 (pairPoint d 0),
    turn (-r*s/d) 1 1 (pairBack d 0)]

-- TASK M820 | 固定高度角度平均的严格反例 | B.5 | M121 | 普通 | 在明确给定的八点路径上证明小参数时内积上界仍成立。反射和重标号给出能量偶性。先算质心的前两阶变化，再估计单指数二阶导与线性势之差。对所有给定范围内的正指数，用负二阶导推出非零小参数的能量严格低于中点，不能把这个例子用于否定镜面最低者结论。
def M820 : Prop := ∀ s ∈ Set.Ioc (0:ℝ) (1/100000),
  let F := fun u => Energy (dot (expPot s)) (anglePath u)
  iteratedDeriv 2 F 0 < 0 ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ → u ≠ 0 →
    Configuration (anglePath u) ∧ MaxLt (anglePath u) (61/200) ∧ F u = F (-u) ∧ F u < F 0

def movingFour (A B x y : ℝ) := signedHeights (A+x) (B+y) (B-y) (A-x)
def centerRange (A B x : ℝ) : Prop :=
  0 < x ∧ B < A ∧ heightBox (A+x) (B+x) (B-x) (A-x) ∧
  MaxLe (movingFour A B x x) (1/3)
def tailDerivative (A B x z : ℝ) :=
  deriv (fun u => Energy (dot (fun t => (max 0 (t-z))^3 / 3)) (movingFour A B u u)) x

-- TASK M821 | 中心化四高度的可行路径与二阶矩 | B.6 | M701 | 普通 | 将四幅值配成 A 加减 x 与 B 加减 x。先由两类最强内积限制推出 x 小于高度差的固定比例，证明把 x 缩到零不会破坏可行性。沿整段保持中心化。利用框架矩阵公式展开二阶矩为四次多项式，给出基点二阶项与严格正的导数，作为后续正谱比较的低次项。
def M821 : Prop := ∀ A B x, centerRange A B x →
  (∀ u ∈ Set.Icc 0 x, Configuration (movingFour A B u u) ∧
    Centered (movingFour A B u u) ∧ MaxLe (movingFour A B u u) (1/3)) ∧
  moment (movingFour A B x x) 2 - moment (movingFour A B 0 0) 2 =
    16*(3*(A^2+B^2)-2+(A+B)^2)*x^2+48*x^4 ∧
  0 < deriv (fun u => moment (movingFour A B u u) 2) x

-- TASK M822 | 非负阈值的导数比较 | B.6.1 | M821 | 普通 | 用带重数的边导数写出截断平方和，先把自内积和同号的简单项配对。再对剩余两组边用反正弦的角和以及相应导数界处理，保留最大活动边交叉的情形。导数以三次截断幂的导数定义，因此过阈值时不需选择单侧导数。处理从零到任意正阈值的完整范围。
def M822 : Prop := ∀ A B x, centerRange A B x → ∀ z : ℝ, 0 ≤ z → 0 ≤ tailDerivative A B x z

-- TASK M823 | 负阈值的导数比较 | B.6.2 | M821,M822 | 普通 | 将负阈值部分转为一次截断幂和的积分。在下尾逐类估计符号，使用中心化下总导数和为零以及二阶矩导数严格正的等式。零端点必须和上一模块对齐。最后还原三次截断核能量的导数，结论适用于全部负阈值，不需要限定恰有几条活动边。
def M823 : Prop := ∀ A B x, centerRange A B x → ∀ z : ℝ, z ≤ 0 → 0 ≤ tailDerivative A B x z

-- TASK M824 | 中心化的普适严格降能变形 | B.6，定理 B.3 | M821,M822,M823,M201,M202,M701,M403 | 普通 | 输入任意已标准化的正负幅值，不假设两面的排序。若净高度均为零先单独验证立方体。其余可按交换与竖轴反向写成共同位移，排除零位移后使用前两种截断比较和严格正的低次项。给出一条对所有正谱同时下降的路径，起点导数严格负；端点必须恢复轴反向并交换两面。
def M824 : Prop := ∀ a b c d : ℝ, heightBox a b c d →
  let X := signedHeights a b c d
  Centered X → MaxLe X (1/3) → ¬ Preserves X (turn (Real.pi/2) 1 (-1)) →
  ∃ γ : ℝ → Points 8, γ 0 = X ∧ ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, Configuration (γ t) ∧ Centered (γ t) ∧ MaxLe (γ t) (1/3)) ∧
    Preserves (γ 1) (turn (Real.pi/2) 1 (-1)) ∧ ∀ f, Spectrum f →
      let F := fun t => Energy (dot f) (γ t)
      deriv F 0 < 0 ∧ StrictAntiOn F (Set.Icc 0 1)

-- TASK M825 | 共同位移曲率与质心罚项 | B.7 | M821,M822,M823,M202,M201,M701,M403 | 普通 | 先在最大内积严格小于三分之一的对称构型沿共同位移把导数下界除以位移取极限，再由可行参数的稠密性把结论扩到闭端。对另一方向单独计算质心平方的二阶导数，验证大系数正指数罚项的领先项。检查归一化方向和未归一化方向之间的二倍差。
def M825 : Prop := ∀ A B, 0 < B → B ≤ A → A < 1 → MaxLe (movingFour A B 0 0) (1/3) →
  (∀ f, Spectrum f → (32/3)*iteratedDeriv 2 f (-1) ≤
    iteratedDeriv 2 (fun u => Energy (dot f) (movingFour A B u u)) 0) ∧
  iteratedDeriv 2 (fun u => moment (movingFour A B (u/Real.sqrt 2) (-u/Real.sqrt 2)) 1) 0 = 32

-- TASK M826 | 非中心化径向平均的反例 | B.7，D.7 | - | 普通 | 取给定四个有理幅值，把它们同时写为平均值和两个位移。用有理包围和指数单调性验证最大内积界与沿半径参数的导数严格为负。原算术见 cert/restrictions/check47.py。只需这个有理点的两个严格结论，无需搜索新的反例或在整个四维区域验证。
def M826 : Prop :=
  let a : ℝ := 9509/12000
  let b : ℝ := 1283/4000
  let c : ℝ := 783/2000
  let d : ℝ := 2981/4000
  let X := fun r : ℝ => movingFour ((a+d)/2) ((b+c)/2) (r*(a-d)/2) (r*(b-c)/2)
  MaxLt (X 1) (324/1000) ∧
  deriv (fun r => Energy (dot (fun t => Real.exp (300*(t-1/3))/300)) (X r)) 1 < -1/100000

-- TASK M827 | 非中心化四高度的可行阈值 | B.8 | M701 | 普通 | 对上界严格低于三分之一的四高度，先确定两面上较大幅值的符号相反。用同面边条件给较小幅值下界，再用跨面乘积上限夹住较大幅值。在可行端点计算所需二次根式，推出 q 至少等于两段接合的参数。该推理不能使用零和条件。
def M827 : Prop := ∀ a b c d q : ℝ, heightBox a b c d → 0 < q → q < 1/3 →
  MaxLe (signedHeights a b c d) q → jointQ ≤ q

-- TASK M828 | 无中心化假设的二阶矩下界与等号 | B.8，定理 B.4 | M827,M351,M122 | 普通 | 同时控制两组幅值的平方和及其差，从框架偏差的平方展开得到单变量下界。逐处追踪不等式取等时各幅值的关系，核对极值构型恰为 AsZ。用二阶矩与框架偏差恒等式把 boundZ 转换为正文的 M₂ 下界，包含接合点的重根。不可直接套用假定中心化的定理 4.9。
def M828 : Prop := ∀ a b c d q : ℝ, heightBox a b c d → 0 < q → q < 1/3 →
  let X := signedHeights a b c d
  MaxLe X q → jointQ ≤ q ∧ 20/3 + boundZ q ≤ moment X 2 ∧
    (moment X 2 = 20/3 + boundZ q ↔ AsZ X q)

end Sphere.Tasks
