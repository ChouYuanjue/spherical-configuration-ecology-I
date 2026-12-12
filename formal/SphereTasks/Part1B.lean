import SphereTasks.Common
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace Sphere.Tasks

variable {n k : ℕ}

def tensorSq (X : Points n) (k : ℕ) : ℝ :=
  ∑ a : Fin k → Fin 3, (∑ i, ∏ j, X i (a j)) ^ 2

-- TASK M121 | 幂矩与张量范数 | 2.2，幂矩 | - | 普通 | 把无序点对幂和改写成平方和，为各阶能量差提供非负下界。按从指标位置到三个坐标的所有映射展开张量，交换坐标和与两个点指标的有限求和次序。对角项由单位条件给出，非对角的两种顺序等量。允许重复点，零次张量采用空积等于一的约定，无须假设点数超过维数。
def M121 : Prop :=
  ∀ (n k : ℕ) (X : Points n), UnitPoints X →
    2 * moment X k = tensorSq X k - n

-- TASK M122 | 一阶与二阶幂矩的精确余项 | 2.2，低阶矩 | M121 | 普通 | 小指数比较必须保留偏离中心化与各向同性的代价。先把一次张量写成坐标和，二次张量写成三个坐标之间的乘积和矩阵。利用该矩阵的迹为点数，把它分解成标量矩阵与无迹矩阵，核实展开平方后的交叉项消失。所得的两个等式均适用于带重数单位点，系数按无序边归一。
def M122 : Prop :=
  ∀ (n : ℕ) (X : Points n), UnitPoints X →
    2 * moment X 1 = ‖∑ i, X i‖^2 - n ∧
    moment X 2 = (n : ℝ)^2/6 - (n : ℝ)/2 + frameError X/2

def vLegendre : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | j+2, t => ((2*(j:ℝ)+3)*t*vLegendre (j+1) t - (j+1 : ℝ)*vLegendre j t)/(j+2 : ℝ)

-- TASK M123 | 勒让德核的平方和表示 | 2.2，球谐加法公式 | - | 普通 | 为多项式下界建立不依赖点集的正定核。按三项递推固定一处取值为一的勒让德多项式，构造次数为给定整数的实球谐正交基，核的旋转不变性和对角积分确定归一化。先在任意两单位向量上给出加法恒等式，再对所有点对求和。基函数要能同时适用于全部点集，包含零次常数。
def M123 : Prop :=
  ∀ l : ℕ, ∃ Y : Fin (2*l+1) → E → ℝ,
    (∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ∑ j, Y j x * Y j y = (2*(l:ℝ)+1) * vLegendre l ⟪x,y⟫) ∧
    ∀ (n : ℕ) (X : Points n), UnitPoints X →
      n + 2 * Energy (dot (vLegendre l)) X =
        (∑ j, (∑ i, Y j (X i))^2) / (2*(l:ℝ)+1)

def expTailEnergy (p : ℕ) (s : ℝ) (X : Points n) : ℝ :=
  Energy (dot (expPot s)) X -
    ∑ j ∈ Finset.range (p+1), s^j / (Nat.factorial j : ℝ) * moment X j

-- TASK M124 | 小指数能量截断后的各阶导数 | 2.2，指数展开 | - | 普通 | 后面需要对收敛后的能量继续求导，故在环境点坐标中统一控制截断余项及其任意固定阶导数。展开幂级数后，对每条边逐阶微分内积幂，单位点处的内积绝对值至多一，系数至多增加次数的固定次幂。用阶乘控制尾和并累加全部边。常数允许依赖点数与两种阶数，指数零处仍成立。
def M124 : Prop :=
  ∀ n p j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 →
    ∀ X : Points n, UnitPoints X →
      ‖iteratedFDeriv ℝ j (expTailEnergy (n := n) p s) X‖ ≤ C * |s|^(p+1)

def sphericalPath (X v : Points n) (s : ℝ) : Points n := fun i =>
  Real.cos (s * ‖v i‖) • X i + (Real.sin (s * ‖v i‖) / ‖v i‖) • v i

-- TASK M125 | 大圆上的一阶和二阶变分 | 2.2，变分 | - | 普通 | 沿各点自己的大圆检验能量变化。先分速度为零与非零两种情形证明单位长度保持，互异性只须在零附近成立。逐边求出速度内积和加速度内积，代入复合函数的二阶链式法则，再按无序边求和。这里只要求势在严格小于一处二次连续可微，不使用碰撞端点的函数值或导数。
def M125 : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ) (X v : Points n),
    ContDiffOn ℝ 2 f (Set.Iio 1) → Configuration X → Tangent X v →
    let e := fun s => Energy (dot f) (sphericalPath X v s)
    (∀ᶠ s in 𝓝 (0 : ℝ), Configuration (sphericalPath X v s)) ∧
    HasDerivAt e (firstVar f X v) 0 ∧ HasDerivAt (deriv e) (secondVar f X v) 0

-- TASK M126 | 极小者的驻点与二阶必要条件 | 2.2，驻点方程 | M125 | 普通 | 把全局弱比较转成各切方向上的局部必要条件。对大圆路径应用一元极小值的一阶及二阶判别，再只移动一个点，把其余点的加权合力投影到切平面。由投影与每个切向量正交推出向量等式。允许原始球面能量有多个同值极小者，也不允许把非负二次型加强为旋转以外正定。
def M126 : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ) (X : Points n),
    ContDiffOn ℝ 2 f (Set.Iio 1) → Minimum (dot f) X →
    Stationary f X ∧ (∀ v, Tangent X v → 0 ≤ secondVar f X v) ∧
    ∀ i, ∑ j ∈ Finset.univ.erase i,
      deriv f ⟪X i,X j⟫ • (X j - ⟪X i,X j⟫ • X i) = 0

def vGram (X : Points n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪X i,X j⟫

def vStress (f : ℝ → ℝ) (X : Points n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then
    -∑ l ∈ Finset.univ.erase i, deriv f ⟪X i,X l⟫ * ⟪X i,X l⟫
  else deriv f ⟪X i,X j⟫

-- TASK M127 | 未张满空间时应力矩阵的半正定性 | 2.2，应力矩阵 | M126 | 普通 | 假定存在公共单位法向，把任意实系数列乘以该向量作为各点的速度。此时每一内积的一阶变化都为零，二阶变分恰好等于应力矩阵的二次型。再从逐点驻点方程推出应力矩阵消去原坐标的每一列，因此也消去原格拉姆矩阵。应力矩阵中各个对角项不能误作势在一处的导数。
def M127 : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ) (X : Points n),
    ContDiffOn ℝ 2 f (Set.Iio 1) → Minimum (dot f) X → ¬ FullRank X →
    (vStress f X).PosSemidef ∧ vStress f X * vGram X = 0

-- TASK M128 | 七点和八点全局极小者张成三维 | 2.2，满秩 | M127,M201,M202 | 普通 | 排除所有点都在过原点平面上的退化情形。若秩不足，利用势的切线下界和两个半正定矩阵乘积的迹非负，把最小性推广至任意维数的互异单位点。内积均值有下界，严格凸且递增时取等只能所有非对角项相同并且质心为零。所得正单纯形矩阵的秩为点数减一，严格超过三维。
def M128 : Prop :=
  ∀ n : ℕ, (n = 7 ∨ n = 8) → ∀ X : Points n, Realizable X → FullRank X

-- TASK M129 | 完整边微分的核 | 2.2，旋转切向量 | - | 普通 | 要从弦长变化恢复全部非旋转变形，先把各点速度排成矩阵。切向条件补齐对角式，全部边微分消失给出两个交叉乘积之和为零。满秩使原点列的每个线性关系也由速度列满足，故速度来自同一个线性算子，再用张成性得到反对称。反向直接展开，缺少满秩时不使用此结论。
def M129 : Prop :=
  ∀ (n : ℕ) (X v : Points n), Configuration X → FullRank X → Tangent X v →
    ((∀ i j, i < j → edgeD X v i j = 0) ↔ Rotational X v)

abbrev Vec (d : ℕ) := Fin d → ℝ

def normalSlice (X v : Points n) : Prop :=
  Tangent X v ∧ ∀ w, Rotational X w → ∑ i, ⟪v i,w i⟫ = 0

def onSlice (X v : Points n) := sphericalPath X v 1

-- TASK M130 | 旋转切向量的正交补与局部截面 | 2.2，局部截面 | M129 | 普通 | 取逐点切空间中与全部旋转速度垂直的子空间。满秩保证三个旋转方向独立。证明逐点指数映射配合原点附近的旋转给出局部参数，原点附近任一构型都能表示且小旋转下表示唯一。旋转的接近程度以其在单位球上的最大位移控制，不能把远处的有限稳定子也纳入唯一性。
def M130 : Prop :=
  ∀ (n : ℕ) (X : Points n), Configuration X → FullRank X →
    ∃ (L : Vec (2*n-3) →ₗ[ℝ] Points n) (r δ : ℝ),
      Function.Injective L ∧ Set.range L = {v | normalSlice X v} ∧
      0 < r ∧ 0 < δ ∧ ∀ Y : Points n, Configuration Y → dist X Y < δ →
      ∃! p : O × Vec (2*n-3), ‖p.2‖ < r ∧ (∀ x, ‖x‖ = 1 → dist (p.1 x) x < r) ∧
        ∀ i, Y i = p.1 (onSlice X (L p.2) i)

def vFrame (X : Points n) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ i, X i a * X i b

-- TASK M131 | 三个基向量与坐标的统一界 | 2.3，三锚坐标 | - | 普通 | 用三个原始点作为基底，保证解单位方程时总有一个坐标导数足够大。在所有三行子式中选取绝对值最大者，用柯西比内公式比较框架矩阵行列式。以克拉默法则控制替换行给出的各系数，把单位向量与其展开式取内积，至少一项绝对值不小于三分之一。允许多个子式并列最大。
def M131 : Prop :=
  ∀ (n : ℕ) (X : Points n), UnitPoints X → FullRank X →
    ∃ b : Fin 3 ↪ Fin n,
      (vFrame X).det ≤ (Nat.choose n 3 : ℝ) * (vGram (X ∘ b)).det ∧
      ∀ i, ∃ u : Vec 3, (∀ j, |u j| ≤ 1) ∧ X i = ∑ j, u j • X (b j) ∧
        ∃ j, 1/3 ≤ |⟪X (b j),X i⟫|

def twoProjection (a b x y : E) : ℝ :=
  ⟪a,x⟫*⟪a,y⟫ + ⟪b,x⟫*⟪b,y⟫ - ⟪a,b⟫ * (⟪a,x⟫*⟪b,y⟫ + ⟪b,x⟫*⟪a,y⟫)

-- TASK M132 | 两个点决定的投影与法向符号 | 2.3，两锚投影 | - | 普通 | 确定两个线性无关的单位向量，求解二阶格拉姆线性方程得到每个点的平面投影。余量为垂直平面的一维法向分量，统一选择一个法向后，每个点的全部入射边必须使用同一个正负号。平方根的非负性须由单位长度证明，余量为零时允许任一符号，改变法向使全部符号同时翻转。
def M132 : Prop :=
  ∀ (n : ℕ) (X : Points n) (a b : E), UnitPoints X → ‖a‖ = 1 → ‖b‖ = 1 → |⟪a,b⟫| < 1 →
    let D := 1 - ⟪a,b⟫^2
    let R := fun i => D - twoProjection a b (X i) (X i)
    ∃ s : Vec n, (∀ i, Sign (s i) ∧ 0 ≤ R i) ∧ ∀ i j,
      D * ⟪X i,X j⟫ = twoProjection a b (X i) (X j) + s i * s j * Real.sqrt (R i * R j)

abbrev GramMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def galeFeasible (K : Submodule ℝ (Vec n)) (H : GramMat n) : Prop :=
  H.PosSemidef ∧ (∀ i, H i i = 1) ∧ ∀ x ∈ K, H.mulVec x = 0

def galeCost (f : ℝ → ℝ) (H : GramMat n) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f (H i j)

def beforeContact (H : GramMat n) (b : Set ℝ) : Prop :=
  ∀ i j, i < j → H i j ∈ b

-- TASK M133 | 仿射依赖空间固定时的凸极小化 | 2.3，仿射 Gale 变换 | - | 普通 | 在垂直于全一向量的指定子空间上要求矩阵消失，固定对角为一。对连续至碰撞的严格凸递增势直接用紧性，奇异势用发散性把有限次水平集限制到碰撞以外。严格凸性给解唯一。若秩为目标维数加一，沿原矩阵减全一矩阵的方向稍作移动，保持半正定并严格减小能量。须先假定存在有限能量可行点。
def M133 : Prop :=
  ∀ (n d : ℕ) (K : Submodule ℝ (Vec n)) (f : ℝ → ℝ) (B : Set ℝ),
    1 ≤ d → d < n → Module.finrank ℝ K = n-d-1 → (∀ x ∈ K, ∑ i, x i = 0) →
    (B = Set.Icc (-1) 1 ∨ (B = Set.Ico (-1) 1 ∧
      Filter.Tendsto f (𝓝[<] (1 : ℝ)) Filter.atTop)) →
    ContinuousOn f B → StrictMonoOn f B → StrictConvexOn ℝ B f →
    (∃ H, galeFeasible K H ∧ beforeContact H B) →
    ∃ G, galeFeasible K G ∧ beforeContact G B ∧ G.rank ≤ d ∧
      ∀ H, galeFeasible K H → beforeContact H B → H ≠ G → galeCost f G < galeCost f H

def affineKernel (X : Points n) : Submodule ℝ (Vec n) where
  carrier := {x | (vGram X).mulVec x = 0 ∧ ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    change _ = _ ∧ _ = _
    simp [Matrix.mulVec_add, hx, hy, Finset.sum_add_distrib, ex, ey]
  smul_mem' := by
    rintro r x ⟨hx,ex⟩
    change _ = _ ∧ _ = _
    simp [Matrix.mulVec_smul, hx, ← Finset.mul_sum, ex]

-- TASK M134 | 驻点由仿射依赖唯一确定 | 2.3，驻点与置换 | M201,M202 | 普通 | 驻点未必是原能量极小点，固定仿射依赖后仍能用严格凸性比较。证明应力矩阵消去点坐标，全一向量的应力二次型严格正。将全一向量投影到格拉姆核，核中其余方向都被竞争矩阵消去，迹只剩非负一项。最后将同一比较应用于同时置换行列的矩阵，得到两种稳定子相等。
def M134 : Prop :=
  ∀ (n : ℕ) (X : Points n) (f : ℝ → ℝ), 2 ≤ n → Configuration X → Spectrum f →
    Stationary f X →
    (∀ H, galeFeasible (affineKernel X) H → beforeContact H (Set.Ico (-1) 1) →
      H ≠ vGram X → galeCost f (vGram X) < galeCost f H) ∧
    ∀ σ : Equiv.Perm (Fin n), vGram (X ∘ σ) = vGram X ↔ affineKernel (X ∘ σ) = affineKernel X

-- TASK M135 | 用迹二次型刻画半正定矩阵的秩界 | 2.3，秩条件 | - | 普通 | 为了保留低秩条件而无须选择具体行列式，考察每个实对称测试矩阵产生的迹二次型。把半正定矩阵的平方根置于测试矩阵两侧，对非零特征值应用柯西不等式。反向在像空间取逆且在核上取零，用投影的迹得到实际秩界。乘积须使用同一矩阵，独立替代的乘积变量不满足此等价。
def M135 : Prop :=
  ∀ (n d : ℕ) (G : GramMat n), G.PosSemidef →
    (G.rank ≤ d ↔ ∀ A : GramMat n, A.transpose = A →
      (A * G).trace ^ 2 ≤ (d:ℝ) * (A * G * A * G).trace)

def pairVelocity (X : Points n) (i j : Fin n) : Points n :=
  let w := xyz (X i 1 * X j 2 - X i 2 * X j 1)
    (X i 2 * X j 0 - X i 0 * X j 2) (X i 0 * X j 1 - X i 1 * X j 0)
  fun l => if i = l then w else if j = l then -w else 0

-- TASK M136 | 中心化切空间的成对速度生成元 | 2.4，成对速度 | - | 普通 | 中心化要求速度之和为零，单点变分不再可用。取两个点的叉积及其相反向量验证切向和中心化。若切向量垂直全部这类速度，则任意两个独立方向对应的仿射直线相交，三个独立方向保证共点。其余点各选两个辅助方向，所得垂直补恰为质心微分的伴随像。对跖点的零速度不影响张成。
def M136 : Prop :=
  ∀ (n : ℕ) (X : Points n), Configuration X → FullRank X → Centered X →
    ∀ v, (Tangent X v ∧ Centered v) ↔
      v ∈ Submodule.span ℝ (Set.range fun p : Fin n × Fin n => pairVelocity X p.1 p.2)

def contactWeights (X : Points n) (q a : ℝ) (w : GramMat n) : Prop :=
  0 ≤ a ∧ (∀ i j, 0 ≤ w i j ∧ (0 < w i j → i < j ∧ ⟪X i,X j⟫ = q)) ∧
  a + ∑ i, ∑ j, w i j = 1 ∧
  ∀ v, Tangent X v → Centered v →
    a * firstVar (fun t => t^2) X v + ∑ i, ∑ j, w i j * edgeD X v i j = 0

-- TASK M137 | 接触约束的非负乘子 | 2.4，Fritz John 条件 | M136 | 普通 | 对固定质心和最大内积上界下的二阶幂矩极小者，在中心化流形中使用非负乘子必要条件。先用张成性验证质心微分满行秩，将驻点式限制到中心化切空间，按无序边保留活跃列，最后归一化全部乘子使其和为一。目标乘子允许等于零，不能预先假定普通约束资格条件成立。
def M137 : Prop :=
  ∀ (n : ℕ) (X : Points n) (q : ℝ), Configuration X → FullRank X → Centered X → MaxLe X q →
    (∀ Y : Points n, Configuration Y → Centered Y → MaxLe Y q → moment X 2 ≤ moment Y 2) →
    ∃ a w, contactWeights X q a w

-- TASK M138 | 八点乘子支撑的列数上界 | 2.4，极小支撑 | M130,M137 | 普通 | 八点质心约束和整体旋转合计除去六维，剩下十维。把目标和各活跃边微分看成这一空间的对偶向量。取非负依赖中支撑最小者，若核维数至少二，沿独立的核方向移动到首次有正系数消失，重新归一化便得到矛盾。支撑数要把目标列算在内，目标乘子为零时只计算边列。
def M138 : Prop :=
  ∀ (X : Points 8) (q a : ℝ) (w : GramMat 8), Configuration X → FullRank X → Centered X →
    contactWeights X q a w → ∃ b u, contactWeights X q b u ∧
      (if b = 0 then 0 else 1) + {p : Fin 8 × Fin 8 | 0 < u p.1 p.2}.ncard ≤ 11

-- TASK M139 | 异常接触阈值的有限性 | 2.4，异常乘子 | M136 | 普通 | 当目标乘子消失时，逐边内积的一阶变化存在正依赖。把单位、中心化、满秩以及归一化关系写成半代数条件。若可行上界无穷多，投影包含一段区间，固定支撑后选取一段可微解。沿上界方向求导，每个支撑内积导数均为一，与加权导数为零冲突。有限性并不排除指定阈值恰为异常值。
def M139 : Prop :=
  ∀ n : ℕ, {q : ℝ | ∃ (X : Points n) (w : GramMat n), Configuration X ∧
    FullRank X ∧ Centered X ∧ MaxLe X q ∧ contactWeights X q 0 w}.Finite

-- TASK M140 | 共同接触邻点与四环恒等式 | 2.4，接触图 | M132 | 普通 | 两个不同单位向量若有正的共同接触内积，这两个点就不可能互为对跖。求出共同邻点在两向量张成平面中的投影，法向上至多有两个选择。两个不同邻点同时存在时，它们的和等于投影的两倍。取范数平方得到四环中两条对角内积的精确关系。正阈值假设不可直接放宽到零。
def M140 : Prop :=
  ∀ (a b : E) (q : ℝ), ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b → 0 < q →
    let N := {x : E | ‖x‖ = 1 ∧ ⟪a,x⟫ = q ∧ ⟪b,x⟫ = q}
    N.Finite ∧ N.ncard ≤ 2 ∧ ∀ c ∈ N, ∀ d ∈ N, c ≠ d →
      c + d = (2*q / (1+⟪a,b⟫)) • (a+b) ∧ (1+⟪a,b⟫)*(1+⟪c,d⟫) = 4*q^2

def separatedBlocks (X Y : Points 4) (q : ℝ) : Prop :=
  0 < q ∧ (∀ i, 2*q < -⟪X i,Y i⟫) ∧ (∀ i j, i ≠ j → 0 < ⟪X i,Y j⟫ ∧ ⟪X i,Y j⟫ ≤ q)

def baryCenter (X : Points 4) (u : Vec 4) : Prop :=
  (∀ i, 0 < u i) ∧ ∑ i, u i = 1 ∧ ∑ i, u i • X i = 0

-- TASK M141 | 两组四点的严格正重心坐标 | 2.4，跨组矩阵 | - | 普通 | 跨组内积取负后，任一三阶主块都严格行对角占优。把对角归一化后展开逆矩阵的诺伊曼级数，得到逐项非负且对角严格正。原矩阵由三维点分解，秩不超过三，故恰为三。将核向量末分量置一再求其余分量，并对转置重复论证，分别得到两组严格正且和为一的重心坐标。
def M141 : Prop :=
  ∀ (X Y : Points 4) (q : ℝ), separatedBlocks X Y q →
    FullRank X ∧ FullRank Y ∧ ∃ u v, baryCenter X u ∧ baryCenter Y v

def weightedFrame (X : Points 4) (u : Vec 4) (x : E) : E :=
  ∑ i, (u i * ⟪X i,x⟫) • X i

def blockCoeff (X Y : Points 4) (q : ℝ) (u : Vec 4) (i j : Fin 4) :=
  u i * (q - ⟪X i,Y j⟫) / q

-- TASK M142 | 加权框架与凸组合 | 2.4，重心恒等式 | M141 | 普通 | 把第二组的每个点恢复为第一组经加权框架逆变换所得四点的凸组合。利用正权与满秩证明加权框架可逆，直接展开系数矩阵，分别用两组重心等于零核对每列和为一及左乘权重的关系。最后将框架作用到所求线性组合，得到原点像。非对角内积等于上界时允许相应系数为零。
def M142 : Prop :=
  ∀ (X Y : Points 4) (q : ℝ) (u v : Vec 4), separatedBlocks X Y q →
    baryCenter X u → baryCenter Y v → ∃ p : Points 4,
    let a := blockCoeff X Y q u
    (∀ i, weightedFrame X u (p i) = (-q) • X i) ∧
    (∀ i j, 0 ≤ a i j) ∧ (∀ j, ∑ i, a i j = 1) ∧
    (∀ i, ∑ j, a i j * v j = u i) ∧ ∀ j, ∑ i, a i j • p i = Y j

-- TASK M143 | 加权框架比较中的平方余项 | 2.4，矩阵不等式 | M142 | 普通 | 在任意测试向量上展开重心公式的方差。逐列的交叉项可用凸组合恒等式消去，再把权重关系代回第一组的二阶矩。用加权框架的定义识别剩余主项，得到逆框架上界与第二组框架之差的非负平方和。测试向量遍历整个三维空间，因此可恢复原矩阵不等式及有零系数的边界情形。
def M143 : Prop :=
  ∀ (X Y : Points 4) (q : ℝ) (u v : Vec 4), separatedBlocks X Y q →
    baryCenter X u → baryCenter Y v → ∀ p : Points 4,
    (∀ i, weightedFrame X u (p i) = (-q) • X i) →
    ∀ z : E, let x := weightedFrame X u z
    q^2 * ⟪x,z⟫ - ⟪weightedFrame Y v x,x⟫ =
      ∑ j, ∑ i, v j * blockCoeff X Y q u i j * ⟪p i - Y j,x⟫^2

def positiveBalance (J : Fin k → Vec n →L[ℝ] ℝ) : Prop :=
  (∀ x, (∀ i, J i x = 0) → x = 0) ∧
  ∃ p : Vec k, (∀ i, 0 < p i) ∧ ∀ x, ∑ i, p i * J i x = 0

-- TASK M144 | 正权平衡给出的线性增长 | 2.6，接触微分 | - | 普通 | 最大内积不光滑，先只处理有限个线性形式。若它们在某单位方向上都非正，严格正权平衡迫使每一项为零，与共同核平凡矛盾。取单位球上这些形式最大值的最小值，再用正齐次性恢复任意向量的估计。零维空间没有单位向量，单独处理原点。需要至少一个指标以便选取达到下界的行。
def M144 : Prop :=
  ∀ d k : ℕ, 0 < k → ∀ J : Fin k → Vec d →L[ℝ] ℝ, positiveBalance J →
    ∃ η : ℝ, 0 < η ∧ ∀ x, ∃ i, η * ‖x‖ ≤ J i x

-- TASK M145 | 有限光滑约束的共同二阶误差 | 2.6，泰勒估计 | - | 普通 | 为不同接触边取同一个邻域与同一个二次误差常数。在原点附近分别选取各实函数二阶连续可微的开球，再缩小半径使二阶微分的算子范数有界。对原点与目标点之间的线段应用一元泰勒公式并用有限性合并常数。允许坐标先限制在光滑约束流形上，结论只涉及已经选定的坐标函数。
def M145 : Prop :=
  ∀ (d k : ℕ) (G : Fin k → Vec d → ℝ), (∀ i, ContDiffAt ℝ 2 (G i) 0) →
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x, ‖x‖ < r → ∀ i,
      |G i x - G i 0 - fderiv ℝ (G i) 0 x| ≤ C * ‖x‖^2

-- TASK M146 | 最大内积在接触点附近的增长 | 2.6，局部增长 | M144,M145 | 普通 | 将正权平衡给出的线性下界应用到恰好取到最大值的边，按方向选择一条接触边，再减去所有边共用的泰勒余项。结论只需找出达到下界的一行，无须预言哪条边在邻点实现最大值。若约束还给出最大值不超过原值加一个小量，进一步缩小球后即可控制坐标偏移至多为该小量的常数倍。
def M146 : Prop :=
  ∀ (d k : ℕ) (G : Fin k → Vec d → ℝ) (q : ℝ), 0 < k →
    (∀ i, G i 0 = q ∧ ContDiffAt ℝ 2 (G i) 0) →
    positiveBalance (fun i => fderiv ℝ (G i) 0) →
    ∃ η C r : ℝ, 0 < η ∧ 0 < C ∧ 0 < r ∧ ∀ x, ‖x‖ < r → ∃ i,
      q + η * ‖x‖ - C * ‖x‖^2 ≤ G i x

-- TASK M147 | 正依赖的伴随矩阵判据 | 2.4，极小支撑 | M138 | 普通 | 把支撑内核恰为一维且存在严格正向量的条件化为有限行列式检验。列矩阵与其格拉姆矩阵的核相同，若核维数至少二则全部余子式为零。单零特征值时伴随矩阵是核方向的外积乘以其余正特征值之积，逐项正等价于生成向量各坐标同号。只有一列时依然使用零阶行列式为一的约定。
def M147 : Prop :=
  ∀ (d k : ℕ) (D : Matrix (Fin d) (Fin k) ℝ), 0 < k →
    let G := D.transpose * D
    (D.rank + 1 = k ∧ ∃ x : Vec k, (∀ i, 0 < x i) ∧ D.mulVec x = 0) ↔
      G.det = 0 ∧ ∀ i j, 0 < G.adjugate i j

-- TASK M148 | 低秩矩阵与仿射依赖子空间 | 2.3，外层极小化 | M133 | 普通 | 要把固定仿射依赖的极小化与全部低秩矩阵比较，需证明相反方向的可行性。由秩与核的维数和先估计核的维数，再在核上加入坐标和为零的线性条件，最多损失一维。取所需维数的子空间并使用原矩阵作为竞争者。结合前面的降秩结果即可比较两层优化的最小值，包含秩严格较小的情形。
def M148 : Prop :=
  ∀ (n d : ℕ) (G : GramMat n), d < n → G.PosSemidef → (∀ i, G i i = 1) → G.rank ≤ d →
    ∃ K : Submodule ℝ (Vec n), Module.finrank ℝ K = n-d-1 ∧
      (∀ x ∈ K, ∑ i, x i = 0) ∧ galeFeasible K G

end Sphere.Tasks
