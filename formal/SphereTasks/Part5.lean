import SphereTasks.Common
import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory Filter
namespace Sphere.Tasks

variable {n k d : ℕ}

def fixedSlice (X v : Points n) : Prop :=
  normalSlice X v ∧ ∀ (Q : O) (σ : Equiv.Perm (Fin n)),
    (∀ i, X (σ i) = Q (X i)) → ∀ i, v (σ i) = Q (v i)

-- TASK M501 | 固定子空间覆盖同一类型的局部商 | 7.1，局部参数 | M101,M102,M110,M130 | 普通 | 从截面到几何类型需核对两个方向。逐点指数映射保持稳定子作用，未保持原格拉姆矩阵的其余置换在小邻域仍不能保持。反向把同类型近点移入截面，由完整群同阶确定稳定置换群不变，再由小旋转表示的唯一性推出截面代表被原稳定子固定。给出固定子空间同一小球内代表的唯一性。
def M501 : Prop :=
  ∀ (n : ℕ) (X : Points n) G L, Configuration X → FullRank X → HasType X G L →
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      (∀ v, fixedSlice X v → ‖v‖ < r → Configuration (onSlice X v) ∧ HasType (onSlice X v) G L) ∧
      ∀ Y : Points n, Configuration Y → HasType Y G L → dist (shape X) (shape Y) < δ →
        ∃! v, fixedSlice X v ∧ ‖v‖ < r ∧ shape Y = shape (onSlice X v)

-- TASK M502 | 整数指数的变分检测全部内积分组 | 7.1，权重微分 | M125 | 普通 | 把同一内积上的各边微分先求和。对正整数指数逐项求导，提出每列的指数因子和每行的指数值，余下是互异正数上的范德蒙德矩阵。由可逆性得到共同核的双向等价。整数指数数目可超过互异内积数，取最前面的方阵即可。反向对所有实内积值求和时要处理没有边的空组。
def M502 : Prop :=
  ∀ (n m : ℕ) (X v : Points n), Configuration X → (InnerValues X).ncard ≤ m →
    ((∀ j : Fin m, firstVar (expPot (j.val+1 : ℝ)) X v = 0) ↔ groupedD X v = 0)

def groupedByOrbits (X : Points n) : Prop :=
  ∀ i j a b, i < j → a < b → ⟪X i,X j⟫ = ⟪X a,X b⟫ →
    ∃ g ∈ FullGroup X, (g (X i) = X a ∧ g (X j) = X b) ∨ (g (X i) = X b ∧ g (X j) = X a)

-- TASK M503 | 每个内积组为单一边轨道时的秩 | 7.1，边轨道 | M129,M130 | 普通 | 在稳定子固定的截面内，同一边轨道上各边的微分相同。由组和消失推出每条边的微分都消失，利用完整边微分的核只由旋转产生，在正交补上得到单射。作为特例，所有内积互异时每条无序边都被固定，至少三个顶点时每个顶点由两条边的交唯一决定，故得到整个商空间的秩。
def M503 : Prop :=
  ∀ (n : ℕ) (X : Points n), Configuration X → FullRank X →
    (groupedByOrbits X → ∀ (d : ℕ) (v : Fin d → Points n),
      (∀ i, fixedSlice X (v i)) → LinearIndependent ℝ v → EdgeRank X d) ∧
    ((InnerValues X).ncard = Nat.choose n 2 → Trivial X ∧ EdgeRank X (2*n-3))

def withNodes (f : ℝ → ℝ) (w : Vec k) (t : ℝ) := f t + ∑ j, w j * expPot (j.val+1 : ℝ) t

def regularMin (f : ℝ → ℝ) (X : Points n) : Prop := UniqueMin f X ∧ Nondegenerate f X

-- TASK M504 | 唯一非退化极小者的光滑分支 | 7.1，分支延拓 | M501,M502,M126,M204,M203,M128 | 普通 | 添入正整数指数，先容许权重在零附近带符号，通过截面驻点方程的隐函数定理取得光滑分支。用紧性在原极小轨道外得到能隙，再限制到正权重以保持允许的势类。将分支微分乘可逆的截面海森矩阵，结合分组微分在有限群平均下不变，证明参数方向秩至少为指定下界。只对七八点使用碰撞排除。
def M504 : Prop :=
  ∀ (n k m r : ℕ) (f : ℝ → ℝ) (X : Points n), (n = 7 ∨ n = 8) →
    FiniteSpectrum f k → regularMin f X → (InnerValues X).ncard ≤ m → EdgeRank X r →
    ∃ (p : Vec m → Points n) (δ : ℝ), 0 < δ ∧ p 0 = 0 ∧ ContDiffAt ℝ 2 p 0 ∧
      (∃ b : Fin r → Vec m, LinearIndependent ℝ (fun i => fderiv ℝ p 0 (b i))) ∧
      ∀ w, ‖w‖ < δ → fixedSlice X (p w) ∧
        ((∀ i, 0 < w i) → regularMin (withNodes f w) (onSlice X (p w)))

-- TASK M505 | 唯一非退化极小者达到类型维数 | 7.1，开集判据 | M501,M504,M128,M129,M201 | 普通 | 用固定子空间的参数球与形状空间的局部双利普希茨对应，把给定上界变为固定子空间维数的上界。分支微分存在同阶非零子式，缩到严格正权重球，固定多余权重，由逆函数定理给出相对于整个类型的开集和准确维数。新增指数与原指数重合时合并正权。零维时使用原构型及局部孤立性。
def M505 : Prop :=
  ∀ (n k d : ℕ) (f : ℝ → ℝ) (X : Points n) G L, (n = 7 ∨ n = 8) →
    FiniteSpectrum f k → regularMin f X → HasType X G L → EdgeRank X d →
    UpperDim n G L d → OpenPart n G L d

-- TASK M506 | 有限多个并列极小者的共同秩下界 | 7.1，有限分支 | M501,M502,M125,M129,M204,M203,M128 | 普通 | 先对全部最低轨道使用同一组新增指数，取共同邻域以保留每支的非零子式。各支持续取得最低值的参数集在正权重球内相对闭，有限并覆盖该球，至少一支在一个小开球上始终最低。固定其余权重，用局部逆函数得到在商距离中双向满足利普希茨估计的光滑参数片。秩下界必须对全部并列者成立，不能预先指定胜出分支。任意缩小参数球，靠近原轨道时原内积组只可能分裂，将新组按原值归并后非零子式仍保持，给出各点分组秩下界。
def M506 : Prop :=
  ∀ (n k r : ℕ) (f : ℝ → ℝ), (n = 7 ∨ n = 8) → FiniteSpectrum f k →
    let A := Shapes (fun X : Points n => Minimum (dot f) X)
    A.Nonempty → A.Finite →
    (∀ X : Points n, Minimum (dot f) X → Nondegenerate f X ∧ EdgeRank X r) →
    ∀ ε : ℝ, 0 < ε → ∃ (X : Points n) (p : Vec r → Points n) (U : Set (Vec r)),
      Minimum (dot f) X ∧ IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ 2 p U ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U,
        c * dist x y ≤ dist (shape (p x)) (shape (p y)) ∧
          dist (shape (p x)) (shape (p y)) ≤ C * dist x y) ∧
      Set.InjOn (fun x => shape (p x)) U ∧ dimH ((fun x => shape (p x)) '' U) = r ∧
      ∀ x ∈ U, FiniteRealizable (p x) ∧ dist (shape (p x)) (shape X) < ε ∧
        EdgeRank (p x) r ∧ Function.Injective (fderiv ℝ p x) ∧
        ∀ G L, HasType X G L → HasType (p x) G L

def highPenalty {α : Type} (g : α → ℝ) (a : Fin k → α → ℝ) (c H : ℝ) (x : α) :=
  g x + c / H * ∑ i, Real.exp (H * a i x)

-- TASK M507 | 指数罚项的全局定位 | 7.2，紧性 | - | 普通 | 以任一可行点比较，实际最低值不超过该点原目标加常数除以罚项参数。若极限点违反一条约束，则连续性使相应指数沿序列发散，与原目标在紧集有下界矛盾。最后由下半连续性把原目标的弱比较传给极限。允许约束最优点不唯一，本结论不假设乘子存在或约束微分独立。
def M507 : Prop :=
  ∀ (d k : ℕ) (K : Set (Vec d)) (g : Vec d → ℝ) (a : Fin k → Vec d → ℝ)
      (c : ℝ) (H : ℕ → ℝ) (p : ℕ → Vec d) (x : Vec d),
    IsCompact K → LowerSemicontinuousOn g K → (∀ i, ContinuousOn (a i) K) →
    (∃ z ∈ K, ∀ i, a i z ≤ 0) → 0 < c → Tendsto H atTop atTop →
    (∀ j, p j ∈ K ∧ ∀ z ∈ K, highPenalty g a c (H j) (p j) ≤ highPenalty g a c (H j) z) →
    Tendsto p atTop (𝓝 x) → x ∈ K ∧ (∀ i, a i x ≤ 0) ∧
    ∀ z ∈ K, (∀ i, a i z ≤ 0) → g x ≤ g z

def hessAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : V → ℝ) (x v : V) :=
  fderiv ℝ (fderiv ℝ g) x v v

-- TASK M508 | 大系数二次项的正定性 | 7.2，矩阵估计 | - | 普通 | 把两类罚项需要的横向正定性独立为紧性命题。在单位球上若存在使合成二次型非正的方向，取收敛子列。第一项沿子列有界，而罚项系数发散，故极限方向落在约束微分核中。核内严格正定与第一项极限非正冲突。只需两项在收敛方向列上的收敛，允许约束相关或核为零。
def M508 : Prop :=
  ∀ (d k : ℕ) (A : ℕ → Vec d → ℝ) (J : ℕ → Vec d → Vec k)
      (a : Vec d → ℝ) (j : Vec d → Vec k) (b : ℕ → ℝ),
    Tendsto b atTop atTop →
    (∀ v w, Tendsto v atTop (𝓝 w) → Tendsto (fun m => A m (v m)) atTop (𝓝 (a w)) ∧
      Tendsto (fun m => J m (v m)) atTop (𝓝 (j w))) →
    (∀ w, ‖w‖ = 1 → j w = 0 → 0 < a w) →
    ∀ᶠ m in atTop, ∀ w, ‖w‖ = 1 → 0 < A m w + b m * ‖J m w‖^2

-- TASK M509 | 满行秩或满列秩时的指数乘子 | 7.2，乘子相容性 | - | 普通 | 为了让罚项导数趋于指定一阶力，满行秩时直接求解各乘子与常数之比的对数方程。满列秩时改为最小化指数和减去原正乘子给出的线性项，沿无穷远方向由单射性证明强制性。后一情形只能保证加权后的梯度相同，个别乘子可以改变。既有行依赖又有非零核时须另证相容。
def M509 : Prop :=
  ∀ (d k : ℕ) (J : Vec d →ₗ[ℝ] Vec k) (c : ℝ) (β : Vec k), 0 < c →
    (∀ i, 0 < β i) → (Function.Surjective J ∨ Function.Injective J) →
    ∃ y, (∀ v, ∑ i, c * Real.exp (J y i) * J v i = ∑ i, β i * J v i) ∧
      (Function.Surjective J → ∀ i, c * Real.exp (J y i) = β i)

-- TASK M510 | 指数余项的全实轴下界 | 7.2，最低点定位 | - | 普通 | 局部极小者未必使罚项指数的自变量保持有界，须给出全实轴下界。非负半轴用指数二阶展开。负半轴把变量改为正数，对一减负指数使用有理函数下界，再从零积分。进一步代入相对于比较点的约束增量，得到足以吸收负二次误差的量；分母中的绝对值保证两侧都可用。
def M510 : Prop :=
  ∀ t : ℝ, t^2 / (2 * (1+|t|)) ≤ Real.exp t - 1 - t

def penaltyOK (g : Vec d → ℝ) (a : Fin k → Vec d → ℝ) (c : ℝ) (y : Vec d) : Prop :=
  let w := fun i => if a i 0 = 0 then c * Real.exp (fderiv ℝ (a i) 0 y) else 0
  let L := fun x => g x + ∑ i, w i * a i x
  0 < c ∧ ContDiffAt ℝ 2 g 0 ∧ (∀ i, ContDiffAt ℝ 2 (a i) 0 ∧ a i 0 ≤ 0) ∧
    fderiv ℝ L 0 = 0 ∧ ∀ v, v ≠ 0 → (∀ i, a i 0 = 0 → fderiv ℝ (a i) 0 v = 0) →
      0 < hessAt L 0 v

def minimizesBall {V : Type} [NormedAddCommGroup V] (f : V → ℝ) (r : ℝ) (x : V) : Prop :=
  ‖x‖ ≤ r ∧ ∀ z, ‖z‖ ≤ r → f x ≤ f z

-- TASK M511 | 罚项极小者的位置及活跃权极限 | 7.2，局部定位 | M508,M510 | 普通 | 用相容向量除以罚项指数作为比较点，并用该处各指数权构造拉格朗日函数。将真实能量差精确分解成其增量和各边指数余项。核上正定给出带负约束平方的下界，用余项吸收该平方，得到位移按指数倒数衰减。再由各活跃余项趋零证明实际权重逐项收敛，非活跃权重指数衰减。
def M511 : Prop :=
  ∀ (d k : ℕ) (g : Vec d → ℝ) (a : Fin k → Vec d → ℝ) (c : ℝ) (y : Vec d),
    penaltyOK g a c y → ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H in atTop, ∀ x, minimizesBall (highPenalty g a c H) r x →
      ‖x‖ ≤ C/H ∧ ∀ i, a i 0 = 0 →
        |H * a i x - fderiv ℝ (a i) 0 y| < ε

-- TASK M512 | 指数罚项的局部唯一性与非退化性 | 7.2，唯一性 | M508,M511 | 普通 | 对闭球内任意两个最低点连接线段。由位置与活跃权估计，约束沿线段的线性插值误差是罚项指数倒数的二次量，故活跃权在整段上一致逼近正乘子。分离海森矩阵中的正平方主项，余下部分在核上保持正定。线段严格凸给出唯一性，单独再取端点重合即得最低点的非退化性。
def M512 : Prop :=
  ∀ (d k : ℕ) (g : Vec d → ℝ) (a : Fin k → Vec d → ℝ) (c : ℝ) (y : Vec d),
    penaltyOK g a c y → ∃ r : ℝ, 0 < r ∧ ∀ᶠ H in atTop,
    let F := highPenalty g a c H
    ∃ x, ‖x‖ < r ∧ minimizesBall F r x ∧ (∀ z, minimizesBall F r z → z = x) ∧
      ∀ v, v ≠ 0 → 0 < hessAt F x v

abbrev MultiCoord (d k n : ℕ) := Vec d × Vec k × Vec n

def momentPenalty {m : ℕ} (D : Vec d) (b : ℝ) (T : MultiCoord d k n → Vec m)
    (P : MultiCoord d k n → ℝ) (z : MultiCoord d k n) :=
  (∑ i, D i * z.1 i ^ 2) / 2 + b * (∑ i, (T z i)^2) / 2 + P z

def momentReg {m : ℕ} (D : ℕ → Vec d) (b : ℕ → ℝ) (T : MultiCoord d k n → Vec m)
    (P : ℕ → MultiCoord d k n → ℝ) (p : MultiCoord d k n → ℝ) : Prop :=
  Tendsto b atTop atTop ∧ (∀ i, (∀ j, 0 < D j i) ∧
    Tendsto (fun j => b j / D j i) atTop (𝓝 0)) ∧
  ContDiffAt ℝ 2 T 0 ∧ (∀ᶠ y in 𝓝 0, T (0,0,y) = 0) ∧
  (∀ w, fderiv ℝ T 0 (0,w,0) = 0 → w = 0) ∧
  ContDiffAt ℝ 2 p 0 ∧ (∀ y, fderiv ℝ p 0 (0,0,y) = 0) ∧
  (∀ y, y ≠ 0 → 0 < hessAt p 0 (0,0,y)) ∧
  (∃ r : ℝ, 0 < r ∧ ∀ j, ContDiffOn ℝ 2 (P j) (Metric.ball 0 r)) ∧
  ∀ z, Tendsto z atTop (𝓝 0) →
    Tendsto (fun j => fderiv ℝ (P j) (z j)) atTop (𝓝 (fderiv ℝ p 0)) ∧
    Tendsto (fun j => fderiv ℝ (fderiv ℝ (P j)) (z j)) atTop (𝓝 (fderiv ℝ (fderiv ℝ p) 0))

-- TASK M513 | 多阶矩罚项的法向位移 | 7.3，缩放驻点方程 | - | 普通 | 将强罚项的各坐标方程分别除以对角权，把余下法向方程除以共同大参数。沿保持自由坐标不变的线段积分法向微分，极限为对角块可逆的下三角矩阵，故逆范数一致有界。由零法向处的残差估计实际法向位移。强罚项坐标或剩余法向坐标均可为空，已假设驻点趋于原点。
def M513 : Prop :=
  ∀ (d k n m : ℕ) D b (T : MultiCoord d k n → Vec m) P p, momentReg D b T P p →
    ∀ x, Tendsto x atTop (𝓝 0) →
    (∀ j, fderiv ℝ (momentPenalty (D j) (b j) T (P j)) (x j) = 0) →
    ∃ C : ℝ, ∀ᶠ j in atTop, b j * (‖(x j).1‖ + ‖(x j).2.1‖) ≤ C

-- TASK M514 | 多阶矩罚项的相邻驻点唯一性 | 7.3，切向正定 | M508,M513 | 普通 | 取两列趋近指定极小点的驻点，在线段上用法向位移界控制罚项中未平方的残差。罚项微分的共同核为自由方向，该方向上的约束二阶导数为零，因而余下海森矩阵每个极限都在核上正定。用大系数正定性推出两列最终相同且各自非退化。应用时还须另行证明全局最低者进入这一邻域。
def M514 : Prop :=
  ∀ (d k n m : ℕ) D b (T : MultiCoord d k n → Vec m) P p, momentReg D b T P p →
    let F := fun j => momentPenalty (D j) (b j) T (P j)
    ∀ x y, Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 0) →
    (∀ j, fderiv ℝ (F j) (x j) = 0 ∧ fderiv ℝ (F j) (y j) = 0) →
    ∀ᶠ j in atTop, x j = y j ∧ ∀ v, v ≠ 0 → 0 < hessAt (F j) (x j) v

-- TASK M515 | 驻点分支上能量的参数导数 | 7.4，参数变分 | M125 | 普通 | 沿光滑分支求导时同时存在势的显式变化和构型的位移。由单位长度微分知位移是合法切向量，驻点方程使后一项为零，保留逐边势参数偏导。只在基点的有限个内积附近要求联合可微，无须在碰撞点延拓。结论可应用于局部极小分支，比较全局能量次序另需能隙或其他竞争排除条件。
def M515 : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ → ℝ) (X : ℝ → Points n),
    DifferentiableAt ℝ X 0 → (∀ᶠ t in 𝓝 0, Configuration (X t)) → Stationary (f 0) (X 0) →
    (∀ u ∈ InnerValues (X 0), DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (0,u)) →
      HasDerivAt (fun t => Energy (dot (f t)) (X t))
        (Energy (dot (fun u => deriv (fun t => f t u) 0)) (X 0)) 0

-- TASK M516 | 两支最低轨道的交换 | 7.4，一阶相变 | M515 | 普通 | 给定两条局部驻点分支，并已由能隙保证每个近参数至少有一支取得最低值且全部最低类都在两支之内。基点两支能量相同，沿参数的能量导数严格有序，故能量差为单根。分左右邻域严格比较后，用全等保持能量恢复各侧的唯一最低全等类。只知共存而不知导数次序时不能得出相变结论。
def M516 : Prop :=
  ∀ (n : ℕ) (f : ℝ → ℝ → ℝ) (X Y : ℝ → Points n),
    Minimum (dot (f 0)) (X 0) → Minimum (dot (f 0)) (Y 0) → shape (X 0) ≠ shape (Y 0) →
    (∀ᶠ t in 𝓝 0, Configuration (X t) ∧ Configuration (Y t) ∧
      (∃ Z : Points n, Minimum (dot (f t)) Z) ∧
      ∀ Z : Points n, Minimum (dot (f t)) Z → shape Z = shape (X t) ∨ shape Z = shape (Y t)) →
    ∀ a b : ℝ, a < b → HasDerivAt (fun t => Energy (dot (f t)) (X t)) a 0 →
      HasDerivAt (fun t => Energy (dot (f t)) (Y t)) b 0 →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), UniqueMin (f t) (X t)) ∧
      (∀ᶠ t in 𝓝[<] (0 : ℝ), UniqueMin (f t) (Y t))

def isCodeRoot (m : ℝ) : Prop :=
  0.21013831273060308 < m ∧ m < 0.21013831273060309 ∧ 3*m^3 - 9*m^2 - 3*m + 1 = 0
def codeM : ℝ := sInf {m : ℝ | isCodeRoot m}
def codeQ : ℝ := 1 / (1+2*Real.sqrt 2)
def gapDepth (M a : ℝ) : ℝ :=
  let t := (1-M^2) * Real.cos (a/2)^2
  (t - M^2)/(t + M^2)

def gapPoints (M : ℝ) (z : Vec 3) : Points 7 :=
  let ω := fun i => 2*Real.pi/3 + z i
  let b := fun i => gapDepth M (ω i)
  ![xyz 0 0 1, polar M 0, polar (-(b 0)) (ω 0/2),
    polar M (ω 0), polar (-(b 1)) (ω 0+ω 1/2),
    polar M (ω 0+ω 1), polar (-(b 2)) (ω 0+ω 1+ω 2/2)]

def optSeven : Points 7 := gapPoints codeM 0
def optEight : Points 8 := fun j =>
  polar ((-1)^j.val * Real.sqrt codeQ) (j.val * (Real.pi/4))

def codeGrowth (X : Points n) (q : ℝ) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ Y : Points n, Configuration Y → dist X Y < r →
    dist (shape X) (shape Y) ≤ C * (maxDot Y - q)

-- TASK M517 | 七点编码的代数根和标准代表 | 8.2，七点坐标 | M101 | 普通 | 七点最小最大内积用三次多项式的一个隔离实根表示。核验两个有理端点的异号和导数严格负，从而下确界确实为唯一根。分别计算北极、上下环内部及跨环的内积，检查十二条接触边和其余三组严格余量。接触图中的度数与邻点度数刻画北极，再从上下环方位确定完整群和轨道。
def M517 : Prop :=
  isCodeRoot codeM ∧ (∀ m, isCodeRoot m → m = codeM) ∧
    Configuration optSeven ∧ MaxEq optSeven codeM ∧ HasType optSeven C3v [1,3,3] ∧
    {e : Fin 7 × Fin 7 | e.1 < e.2 ∧ ⟪optSeven e.1,optSeven e.2⟫ = codeM}.ncard = 12

-- TASK M518 | 七点最优球面编码的全局定理 | 8.1，Schütte 与 van der Waerden 七点定理 | M101,M517,M586,M587,M588 | 普通 | 先用严格更优排除得到一条内积至少等于参照值的边，结合全体内积有界推出最大内积的全局下界。若达到下界，取出等号边，将接触图标号和完整内积表的恢复依次代入格拉姆全等判据。反向对全等构型按同一置换逐边比较，置换颠倒下标顺序时交换内积两项。标准代表的可行性与可达性均单独保留。
def M518 : Prop :=
  MaxEq optSeven codeM ∧ Configuration optSeven ∧
    ∀ X : Points 7, Configuration X → codeM ≤ maxDot X ∧
      (maxDot X = codeM ↔ shape X = shape optSeven)

-- TASK M519 | 八点最优球面编码的全局定理 | 8.1、8.4，Schütte 与 van der Waerden 八点定理 | M101,M589,M590,M591 | 普通 | 先以显式置换把交替标号的八点编码换成公共反棱柱代表。由严格更优排除得到最大内积下界，取等时把识别出的循环标号与标准构型的步距内积表逐项对应，得到一次同时置换全部行列的格拉姆矩阵等式。用全等判据恢复几何类型并验证反向取等。全空间下界、等号恢复与参照计算可独立验收。
def M519 : Prop :=
  Configuration optEight ∧ MaxEq optEight codeQ ∧ shape optEight = shape (antiprism codeQ) ∧
    ∀ X : Points 8, Configuration X → codeQ ≤ maxDot X ∧
      (maxDot X = codeQ ↔ shape X = shape optEight)

def softExp (s t : ℝ) := (Real.exp (s*t)-1)/s
def cappedPot (f : ℝ → ℝ) (M c H t : ℝ) := f t + c/H * Real.exp (H*(t-M))
def capMin (f : ℝ → ℝ) (M : ℝ) (X : Points n) : Prop :=
  Configuration X ∧ MaxLe X M ∧
  ∀ Y : Points n, Configuration Y → MaxLe Y M → Energy (dot f) X ≤ Energy (dot f) Y

def attainedRank (n : ℕ) (f : ℝ → ℝ) (G : Set (E → E)) (L : List ℕ) (d : ℕ) : Prop :=
  ∃ X : Points n, regularMin f X ∧ HasType X G L ∧ EdgeRank X d

def contactD (X : Points n) (q : ℝ) (v : Points n) : Prop :=
  ∀ i j, i < j → ⟪X i,X j⟫ = q → edgeD X v i j ≤ 0

-- TASK M520 | 七点接触行与局部线性增长 | 8.2，接触秩 | M517,M130,M146 | 普通 | 固定北极和共同方位，分别对北极边、跨层接触和下环接触求导。前三组的加权和为零且系数为正，故所有接触微分非正时它们必全为零。先解前九条得到两个间隙自由度，再取任意两条下环边消去这两个自由度。在无旋转截面中应用局部增长估计，转回几何距离，结论只涉及编码附近。
def M520 : Prop :=
  (∀ v, Tangent optSeven v → contactD optSeven codeM v → Rotational optSeven v) ∧
    codeGrowth optSeven codeM

def sevenForce (s : ℝ) (v : Points 7) (a b : ℝ) :=
  firstVar (softExp s) optSeven v +
  a * (edgeD optSeven v 0 1 + edgeD optSeven v 0 3 + edgeD optSeven v 0 5) +
  b * (edgeD optSeven v 1 2 + edgeD optSeven v 3 2 + edgeD optSeven v 3 4 +
       edgeD optSeven v 5 4 + edgeD optSeven v 5 6 + edgeD optSeven v 1 6)

-- TASK M521 | 七点编码处两种乘子在正半轴严格为正 | 8.2、D.4.2，接触乘子 | M517,M125 | 大数值 | 对上环高度与下环深度分别求导，解出北极边及跨层边的共同乘子，并用镜面对称处理角向。核验任意正指数的两组乘子严格为正。参照 cert/near/near.py 中七点乘子的归一化，在零至八分段控制指数和，尾部保留首项并用八处的负项下界，验证区间端点及完整覆盖。
def M521 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ v, Tangent optSeven v → sevenForce s v a b = 0

-- TASK M522 | 七点九条接触等式和间隙参数 | 8.1、8.2，恢复等式 | M518,M520,M521 | 普通 | 由编码唯一性和局部增长将可行点限制到与放宽量同阶的邻域。用九条独立接触的余量作为部分坐标，将余量改成零后，向三间隙相等的基准点插值恢复其余约束。正乘子产生的一阶收益超过补坐标方向的代价。逐个解下环点的两个等内积条件，得到方位中点和有理深度，余量为零时也允许。
def M522 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ X : Points 7, capMin (softExp s) (codeM+δ) X →
      ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ C*δ ∧ shape X = shape (gapPoints (codeM+δ) z)

def gapLine (M v : ℝ) := gapPoints M ![2*v, -v, -v]
def sevenCoef (j : ℕ) (s M : ℝ) :=
  iteratedDeriv j (fun v => Energy (dot (softExp s)) (gapLine M v)) 0 / (j.factorial : ℝ)
def sevenL : ℝ :=
  let m := codeM
  let b := (1-5*m^2)/(1+3*m^2)
  let r := Real.sqrt (1-m^2)
  let R := Real.sqrt (1-b^2)
  let k := Real.sqrt 3 * r * R / 2
  (1+48*b*m/(1+3*m^2)^2) / (3*b*k/(4*(m+b*r/(2*R)))+Real.sqrt 3*R^2/4)
def sevenXi (s : ℝ) := deriv (sevenCoef 2 s) codeM - sevenL * sevenCoef 3 s codeM
def sevenThreshold := sInf {s : ℝ | 0 < s ∧ sevenCoef 2 s codeM = 0}

-- TASK M523 | 七点二阶选择的唯一临界指数 | 8.3、D.4.2、D.4.3，系数判号 | M517 | 大数值 | 沿间隙变化为二、一负、一负的直线取二次系数。参照 cert/near/near.py 的 edges7 与 one_root，把解析导数先化成指数与一次多项式乘积之和，除以最大指数项。分别证明隔离区间两侧严格异号、内部导数正和无穷尾正，从而定义中的下确界确是唯一正根。三次系数按同一条有向直线取值。
def M523 : Prop :=
  3.6015637 < sevenThreshold ∧ sevenThreshold < 3.6015639 ∧
    0 < deriv (fun s => sevenCoef 2 s codeM) sevenThreshold ∧
    ∀ s : ℝ, 0 < s →
      (sevenCoef 2 s codeM < 0 ↔ s < sevenThreshold) ∧
      (sevenCoef 2 s codeM = 0 ↔ s = sevenThreshold) ∧
      3 * sevenCoef 2 s codeM < sevenCoef 3 s codeM

-- TASK M524 | 七点临界三次项与混合势反向选择 | 8.3、D.4.3，临界系数 | M523 | 大数值 | 在纯临界根的隔离区间内，同时求二次系数对内积上界的导数与三次项。再把十分之一和二十两个指数的原子相加，选权使二次项抵消。参照 cert/near/near.py 的 edges7，按截断级数及一阶参数微分重算，分别验证归一化后的严格区间。混合势归一化按第一个指数进行，权重须严格为正。
def M524 : Prop :=
  let a := sevenThreshold
  let w := -(sevenCoef 2 (1/10) codeM) / sevenCoef 2 20 codeM
  15.24681 < Real.exp (-codeM*a)*sevenXi a ∧ Real.exp (-codeM*a)*sevenXi a < 15.24685 ∧
    0 < w ∧ sevenCoef 2 (1/10) codeM + w * sevenCoef 2 20 codeM = 0 ∧
    Real.exp (-codeM/10) * (sevenXi (1/10) + w * sevenXi 20) < -97.8574

-- TASK M525 | 七点缩放三角形的三次极小化 | 8.3，临界分支 | - | 普通 | 在三个分量和为零且各自不超过同一正数的平面三角形中，固定平方和后用三次多项式的实根条件控制乘积。验证负的极端乘积由一个负分量及两个相等的正分量取得。沿半径比较二次项和三次项，内点的正驻点只能是极大值。结论同时保留中心和顶点等能时的全部竞争者，不把极限并列当成有限尺度共存。
def M525 : Prop :=
  ∀ (L K B : ℝ) (z : Vec 3), 0 < L → 0 < B → (∑ i, z i) = 0 → (∀ i, z i ≤ L) →
    let F := fun x : Vec 3 => K/6 * (∑ i, x i^2) + B/2 * ∏ i, x i
    (∀ x : Vec 3, (∑ i, x i) = 0 → (∀ i, x i ≤ L) → F z ≤ F x) ↔
      (z = 0 ∧ L*B ≤ K) ∨ (K ≤ L*B ∧ ∃ i, z i = -2*L)

-- TASK M526 | 七点中心分支及临界根的归属 | 8.3，中心 | M522,M523,M524,M525 | 普通 | 用间隙的置换对称性确定二阶、三阶齐次项。二次系数正时直接在整个小邻域证明严格凸；纯临界指数时需改按放宽量的三次方缩放，使用三次极小化和严格正的临界差排除顶点。用二阶导数收敛把中心附近的正曲率转回真实约束域。证明每个最低者都与等间隙代表全等，含临界端点。
def M526 : Prop :=
  ∀ s : ℝ, sevenThreshold ≤ s → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ X : Points 7, Configuration X → (capMin (softExp s) (codeM+δ) X ↔
      shape X = shape (gapLine (codeM+δ) 0))

-- TASK M527 | 七点镜面顶点的确切位置 | 8.3，顶点 | M522,M523,M525 | 普通 | 负二次系数下，按放宽量平方归一，极限函数在三角形的三个顶点最小。验证两条活跃下环约束在每个顶点微分独立，真实内向导数保持严格正号，因此两条余量同时消失。用唯一性与反射得到两个相等的正间隙，并按一阶展开控制顶点参数。三个顶点只相差标号及正交变换。
def M527 : Prop :=
  ∀ s : ℝ, 0 < s → s < sevenThreshold →
    ∃ w : ℝ → ℝ, Tendsto (fun δ => w δ / δ) (𝓝[>] 0) (𝓝 sevenL) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < w δ ∧
        ∀ X : Points 7, Configuration X → (capMin (softExp s) (codeM+δ) X ↔
          shape X = shape (gapLine (codeM+δ) (-w δ)))

-- TASK M528 | 七点两个不同极小类在有限指数处共存 | 8.3，有限罚项共存 | M507,M509,M512,M523,M524,M525,M526,M527 | 普通 | 把原指数写为临界值加上放宽量的常数倍，选取临界差两侧的一段闭区间。对中心和顶点两种局部极小者分别核验严格条件并在区间上一致延拓。紧性排除第三类最低者，在端点传递严格能量次序后用介值定理求有限参数共存。两类使用同一个势和同一个指数，不能由极限模型等能直接推出。
def M528 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    ∃ (s : ℝ) (X Y : Points 7), 0 < s ∧ s < H ∧
      let f := cappedPot (softExp s) (codeM+δ) c H
      Minimum (dot f) X ∧ Minimum (dot f) Y ∧ shape X ≠ shape Y ∧
        HasType X C3v [1,3,3] ∧ HasType Y Cs [1,1,1,2,2]

-- TASK M529 | 七点两支的有限罚项与唯一性 | 8.1，定理 8.1 七点部分 | M501,M507,M509,M512,M521,M526,M527 | 普通 | 分别在中心的九条活跃边和镜面顶点的十一条活跃边上核对微分秩、正乘子及约束切向海森矩阵。固定原指数和罚项系数，先取充分小的放宽量，再取充分大的有限罚项指数。用紧性及局部唯一性得到唯一全局全等类，核实完整群及轨道分拆。纯临界值归入中心，不声称阈值对指数一致。
def M529 : Prop :=
  ∀ s c : ℝ, 0 < s → 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    ∃ X : Points 7, regularMin (cappedPot (softExp s) (codeM+δ) c H) X ∧
      (if s < sevenThreshold then HasType X Cs [1,1,1,2,2] else HasType X C3v [1,3,3])

-- TASK M530 | 七点中心的两个独立内积组 | 8.8，七点中心 | M526,M529,M523 | 普通 | 在中心构型固定北极后，以两个环的高度作局部参数。北极到下环的内积与上环内部内积均已在编码处和其余各组分开，分别求导得到两个独立方向。沿有限罚项分支用连续性保持严格间隔和非零子式。按每组边的实际重数核实分组微分的秩，量词次序与全局分支定理一致。
def M530 : Prop :=
  ∀ s c : ℝ, sevenThreshold ≤ s → 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    attainedRank 7 (cappedPot (softExp s) (codeM+δ) c H) C3v [1,3,3] 2

-- TASK M531 | 七点镜面顶点的六个独立内积组 | 8.8，七点镜面顶点 | M527,M529 | 普通 | 固定北极和镜面，取四个高度与两方位角。用两条北极到下环的组及两组远端跨环弦确定四个高度，再用上下镜像对的内部弦确定方位。子式可在编码处按指定边先算，但分组分离要在正放宽量处逐个验证，特别是上下环内部的剩余弦。严格分离及秩再随有限罚项延拓保持。
def M531 : Prop :=
  ∀ s c : ℝ, 0 < s → s < sevenThreshold → 0 < c →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    attainedRank 7 (cappedPot (softExp s) (codeM+δ) c H) Cs [1,1,1,2,2] 6

-- TASK M532 | 七点三重轴类型的二维相对开集 | 8.8，定理 8.1 的开集 | M109,M505,M523,M530 | 普通 | 选取高于临界值的一个固定正指数及正罚项系数，再依次固定小放宽量和大罚项指数。把势写成两项正指数与常数，移去常数不改变极小者，指数可取互异。利用两个独立分组及该完整类型的几何上界应用开集判据。开集中各个形状可以分别选择实现谱，新增正指数不受两项限制。
def M532 : Prop :=
  OpenPart 7 C3v [1,3,3] 2

-- TASK M533 | 七点三固定点单镜面的六维相对开集 | 8.8，定理 8.1 的开集 | M107,M505,M523,M531 | 普通 | 取一个严格位于零与七点临界值之间的指数。先用镜面顶点的唯一全局性和非退化性固定一个真实有限势，再以六个独立微分和单镜面层的参数上界应用开集判据。明确镜面上有三个固定点，另四点组成两个交换对。开集相对于此完整类型，不能把仍含有该反射的更大群类型一并计入。
def M533 : Prop :=
  OpenPart 7 Cs [1,1,1,2,2] 6

def eightK := 1 + 1 / Real.sqrt 2
def eightL := (1+eightK)/(codeQ*eightK)

def contact8Rank (I : Set (Fin 8)) (r : ℕ) : Prop :=
  let S := {i : Fin 8 × Fin 8 | i.2 = i.1 + 2 ∨ (i.1 ∈ I ∧ i.2 = i.1 + 1)}
  let rows := fun p : S => fun v : {u : Points 8 // Tangent optEight u} =>
    edgeD optEight v.1 p.1.1 p.1.2
  Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) = r

-- TASK M534 | 八点接触秩与编码局部增长 | 8.4、D.4.2，接触行秩 | M130,M146,M519 | 普通 | 按步距二、一步分别定义接触行。先按主轴半转的奇偶子空间分解高度与方位速度，算出步距二的秩，再逐对加入互换的步距一行，核验五种秩。对全体行利用严格正权关系推出局部线性增长。最远弦构成八边形循环，用其自同构给出群的上界，另展现全部群元素。可对照 cert/near/near.py 的 rank。
def M534 : Prop :=
  HasType optEight D4d [8] ∧ codeGrowth optEight codeQ ∧
    contact8Rank ∅ 8 ∧ (∀ j, contact8Rank {j, j+4} 10) ∧
    contact8Rank {1,2,5,6} 12 ∧ contact8Rank {1,2,3,5,6,7} 13 ∧ contact8Rank Set.univ 13

def inHalf (M u v ψ : ℝ) : Points 8 :=
  let a := Real.sqrt M * Real.exp u
  let b := Real.sqrt M * Real.exp v
  let h := Real.sqrt M * Real.exp (-u)
  let e := Real.sqrt M * Real.exp (-v)
  let θ := Real.pi/4+ψ
  ![polar a 0, polar (-b) θ, polar h (Real.pi/2), polar (-e) (θ+Real.pi/2),
    polar a Real.pi, polar (-b) (θ+Real.pi), polar h (3*Real.pi/2), polar (-e) (θ+3*Real.pi/2)]

def cfLine (j : ℕ) (f : ℝ → ℝ) (M : ℝ) (u v ψ : ℝ → ℝ) : ℝ :=
  iteratedDeriv j (fun x => Energy (dot f) (inHalf M (u x) (v x) (ψ x))) 0 / (j.factorial : ℝ)
def heightCoef (f : ℝ → ℝ) (M : ℝ) := cfLine 2 f M id 0 0
def eightAlpha (s : ℝ) := 2 * heightCoef (softExp s) codeQ / codeQ
def eightGamma (s : ℝ) := 2 * cfLine 2 (softExp s) codeQ 0 0 id
def eightSigma (s : ℝ) :=
  eightAlpha s / (codeQ*eightK^2) + 2*eightGamma s/(1-codeQ)^2
def eightBeta (s : ℝ) :=
  expPot s codeQ / Real.sqrt 2 + (1-1/Real.sqrt 2)*expPot s (-3*codeQ) - expPot s (2*codeQ-1)

def oddCurvature (s : ℝ) (v : Points 8) :=
  secondVar (softExp s) optEight v +
    eightBeta s * ∑ i, (2*⟪v i,v (i+2)⟫ - codeQ * (‖v i‖^2+‖v (i+2)‖^2))

-- TASK M535 | 八点步距二乘子与奇方向的正曲率 | 8.4、D.4.2，约束二阶变分 | M125,M534 | 普通 | 沿统一平方高度变化求目标对步距二接触的乘子，用严格凸性和单调性判正。求约束切向二次型时须加入乘子乘边的二次变分。按循环移位分解，半转奇空间模旋转后只余二维，检查代表方向的曲率。扭转方向的正性可由双曲正切小于正自变量得到。有限求和参照 cert/near/near.py 的 exact8。
def M535 : Prop :=
  ∀ s : ℝ, 0 < s → 0 < eightBeta s ∧ 0 < eightGamma s ∧
    (∀ v, Tangent optEight v → firstVar (softExp s) optEight v +
      eightBeta s * ∑ i, edgeD optEight v i (i+2) = 0) ∧
    ∀ v, Tangent optEight v → ¬ Rotational optEight v →
      (∀ i, edgeD optEight v i (i+2) = 0) →
      (∀ i, v (i+4) = -(halfTurn (xyz 0 0 1) (v i))) → 0 < oddCurvature s v

def eightT1 := sInf {s : ℝ | 0 < s ∧ eightSigma s = 0}
def eightT2 := sInf {s : ℝ | 0 < s ∧ eightAlpha s = 0}

-- TASK M536 | 两个八点临界指数的唯一性 | 8.4、D.4.2，二阶系数 | M535 | 大数值 | 将高度和扭转方向的二次变分按三类内积求和，复核归一化系数。参照 cert/near/near.py 的 exact8、one_root，在原点精确消去常数，近零用导数负代替函数严格负。对两个根分别覆盖左右闭区间和根所在的小区间，证明无穷尾严格为正。根须是正半轴唯一零点，且两根之间顺序严格。
def M536 : Prop :=
  1.4344626 < eightT1 ∧ eightT1 < 1.4344628 ∧ 2.4421840 < eightT2 ∧ eightT2 < 2.4421842 ∧
    0 < deriv eightSigma eightT1 ∧ 0 < deriv eightAlpha eightT2 ∧
    ∀ s : ℝ, 0 < s →
      (eightSigma s < 0 ↔ s < eightT1) ∧ (eightSigma s = 0 ↔ s = eightT1) ∧
      (eightAlpha s < 0 ↔ s < eightT2) ∧ (eightAlpha s = 0 ↔ s = eightT2)

-- TASK M537 | 八点约束极小者的八个等式与半转 | 8.1、8.4，等式恢复与奇方向 | M519,M534,M535 | 普通 | 先由八个步距二接触行独立及正乘子恢复八个等式，基准点用平方高度等于内积上界的反棱柱。将点与主轴半转像在等变坐标中平均，奇方向正曲率带来二次收益。恢复余下不等式只需二次位移，能量代价还多一个放宽量因子。再用半转点对的方位和高度乘积给出三个实坐标。包含临界原势。
def M537 : Prop :=
  ∀ (k : ℕ) (f : ℝ → ℝ), FiniteSpectrum f k →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8,
      capMin f (codeQ+δ) X → ∃ u v ψ : ℝ, |u|+|v|+|ψ| ≤ C*δ ∧
        shape X = shape (inHalf (codeQ+δ) u v ψ)

def curveD (M v : ℝ) :=
  let b := Real.sqrt M * Real.exp v
  let e := Real.sqrt M * Real.exp (-v)
  let k := M*(b+e)/(1+M)
  Real.sqrt (k^2+1-b^2-e^2)-k
def curveU (M v : ℝ) := Real.log (Real.sqrt M / curveD M v)
def curveV (M : ℝ) := sInf {v : ℝ | 0 < v ∧ curveU M v = v}
def curvePsi (M v : ℝ) :=
  let d := curveD M v
  let e := Real.sqrt M * Real.exp (-v)
  Real.arccos ((M+d*e)/(Real.sqrt (1-d^2) * Real.sqrt (1-e^2))) - Real.pi/4
def alongCurve (M v : ℝ) := inHalf M (curveU M v) v (curvePsi M v)
def curveEnergy (f : ℝ → ℝ) (M v : ℝ) := Energy (dot f) (alongCurve M v)
def curveCoef (j : ℕ) (s : ℝ) :=
  iteratedDeriv j (curveEnergy (softExp s) codeQ) 0 / (j.factorial : ℝ)

-- TASK M538 | 半转固定空间内的约束曲线 | 8.5，精确参数 | M537 | 普通 | 改变两层的起始点与方位，取两对高度对数变化有序的代表。高度二次系数负时，两方向上能量分别严格凹，故两条近端约束都取等。联立正余弦方程并选取正确平方根，确定高度与扭角。证明端点是第一个正根且随放宽量线性变化，曲线可行。核验两端和开区间的完整群，不能只验证含有指定子群。
def M538 : Prop :=
  Tendsto (fun δ => curveV (codeQ+δ) / δ) (𝓝[>] 0) (𝓝 eightL) ∧
  (∀ᶠ δ in 𝓝[>] (0 : ℝ), let M := codeQ+δ
    0 < curveV M ∧ curveU M (curveV M) = curveV M ∧
    ∀ v, 0 ≤ v → v ≤ curveV M →
      let X := alongCurve M v
      Configuration X ∧ MaxLe X M ∧
        (v = 0 → HasType X C2v [4,2,2]) ∧ (v = curveV M → HasType X D2 [4,4]) ∧
        (0 < v → v < curveV M → HasType X C2 [2,2,2,2])) ∧
  ∀ (k : ℕ) (f : ℝ → ℝ), FiniteSpectrum f k → heightCoef f codeQ < 0 →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, capMin f (codeQ+δ) X →
      ∃ v, 0 ≤ v ∧ v ≤ curveV (codeQ+δ) ∧ shape X = shape (alongCurve (codeQ+δ) v)

-- TASK M539 | 八点单指数原势的三种约束极小者 | 8.5、8.6，端点选择 | M535,M536,M537,M538 | 普通 | 高度二次系数为正时，主轴半转固定空间三个方向上曲率均正，对称中心就是唯一极小点。该系数为负时沿曲线使用参数平方，求导得到第一临界函数的正倍数，在两次临界之间取左端，小于第一临界值取右端。逐个排除其他可行点，三段结论均不包含两个临界指数的等号。
def M539 : Prop :=
  (∀ s : ℝ, 0 < s → curveCoef 2 s = codeQ^2 * eightK^2/2 * eightSigma s) ∧
    ∀ s : ℝ, 0 < s → s ≠ eightT1 → s ≠ eightT2 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), let M := codeQ+δ
        ∀ X : Points 8, Configuration X →
          (capMin (softExp s) M X ↔ shape X = shape
            (if s < eightT1 then alongCurve M (curveV M)
             else if s < eightT2 then alongCurve M 0 else antiprism M))

def mixW0 := -(curveCoef 2 (1/10)) / curveCoef 2 20
def mixW (M : ℝ) :=
  -(deriv (curveEnergy (softExp (1/10)) M) (curveV M / 2)) /
    deriv (curveEnergy (softExp 20) M) (curveV M / 2)
def mixSoft (w t : ℝ) := softExp (1/10) t + w * softExp 20 t

-- TASK M540 | 八点曲线的二次与四次系数 | 8.6、D.4.3，曲线系数 | M536,M538 | 大数值 | 将二十八条边沿精确约束曲线展开到四阶。参照 cert/near/near.py 的 coeff，用倒数、正平方根和指数的逐阶递推核验两个固定原子的系数及单原子临界值的负四次系数。取唯一消去二次项的正混合权，另验其四次项严格正且高度系数仍负，后二者分别保证曲率和归约有效。
def M540 : Prop :=
  -0.035411 < curveCoef 2 (1/10) ∧ curveCoef 2 (1/10) < -0.035410 ∧
    0.35606 < curveCoef 4 (1/10) ∧ curveCoef 4 (1/10) < 0.35607 ∧
    5107.71 < curveCoef 2 20 ∧ curveCoef 2 20 < 5107.72 ∧
    34818.29 < curveCoef 4 20 ∧ curveCoef 4 20 < 34818.30 ∧
    -3.77725 < curveCoef 4 eightT1 ∧ curveCoef 4 eightT1 < -3.77723 ∧
    0 < mixW0 ∧ 0.59745 < curveCoef 4 (1/10) + mixW0 * curveCoef 4 20 ∧
    eightAlpha (1/10) + mixW0 * eightAlpha 20 < -0.14286

-- TASK M541 | 两个原子在曲线内部选取手性半转构型 | 8.6，内部点 | M537,M538,M539,M540 | 普通 | 在端点参数一半处调节两原子的权重，使曲线能量一阶导数恰为零。两导数以相同的一次因子消失，除去因子后分母趋于严格正的二次系数。证明权重收敛且最终为正，曲线归约在极限权重附近一致有效。以参数平方计，整个区间上的二阶导数严格为正，故所得内部点唯一且沿曲线非退化。
def M541 : Prop :=
  Tendsto (fun δ => mixW (codeQ+δ)) (𝓝[>] 0) (𝓝 mixW0) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), let M := codeQ+δ
      let f := mixSoft (mixW M)
      0 < mixW M ∧ 0 < iteratedDeriv 2 (curveEnergy f M) (curveV M/2) ∧
        ∀ X : Points 8, Configuration X →
          (capMin f M X ↔ shape X = shape (alongCurve M (curveV M/2)))

def positiveContact (X : Points 8) (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ w : Fin 8 → Fin 8 → ℝ,
    (∀ i j, i < j → (⟪X i,X j⟫ = M → 0 < w i j) ∧ (⟪X i,X j⟫ ≠ M → w i j = 0)) ∧
    (∀ v, Tangent X v → firstVar f X v +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * edgeD X v i j = 0) ∧
    ∀ v, Tangent X v → ¬ Rotational X v →
      (∀ i j, i < j → ⟪X i,X j⟫ = M → edgeD X v i j = 0) →
      0 < secondVar f X v + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * (2*⟪v i,v j⟫ - M*(‖v i‖^2+‖v j‖^2))

-- TASK M542 | 全空间活跃边乘子和核上的正曲率 | 8.6，活跃约束 | M534,M535,M539,M541 | 普通 | 先在偶空间内对两条饱和约束解线性方程，逆矩阵的正对角及非负非对角给出严格正乘子。右端点多一条等式，沿曲线求导来决定第三乘子，再用交换对称补全。将乘子均分给半转互换的两条边，恢复奇方向驻点式。十二边核为曲线切线，十四边核在旋转商为零，反棱柱另用正曲率。
def M542 : Prop :=
  (∀ s : ℝ, 0 < s → s ≠ eightT1 → s ≠ eightT2 →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, capMin (softExp s) (codeQ+δ) X →
      positiveContact X (codeQ+δ) (softExp s)) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), let M := codeQ+δ
      positiveContact (alongCurve M (curveV M/2)) M (mixSoft (mixW M))

-- TASK M543 | 八点单指数的有限罚项延拓 | 8.1、8.6，定理 8.1 八点三行 | M501,M507,M509,M512,M534,M538,M539,M542 | 普通 | 根据活跃接触矩阵的秩选用满行或满列秩的相容性结论。先固定正原指数及罚项常数，再固定小放宽量，最后增加罚项指数。以全局紧性、局部唯一性和稳定子保持把三种不同约束极小者延拓为唯一非退化的全局最低全等类。排除两个临界等号，不把平方高度或约束等式原封不动带到有限参数。
def M543 : Prop :=
  ∀ s c : ℝ, 0 < s → 0 < c → s ≠ eightT1 → s ≠ eightT2 →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop, ∃ X : Points 8,
      regularMin (cappedPot (softExp s) (codeQ+δ) c H) X ∧
      (if s < eightT1 then HasType X D2 [4,4] else if s < eightT2
       then HasType X C2v [4,2,2] else HasType X D4d [8])

-- TASK M544 | 八点三指数手性半转的全局实现 | 8.6，定理 8.1 补充 | M501,M507,M509,M512,M534,M538,M541,M542 | 普通 | 将曲线内部唯一最低点代入全空间接触微分。十二条活跃边满行秩，商下仅余一个曲线方向，曲率由调权后的严格凸性给出。固定放宽量和相应正权重后再取充分大有限罚项指数。证明得到的势恰可由三项正指数和常数写出，且完整点群只含主轴半转，尚不由三原子本身断言七维开集。
def M544 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
    let M := codeQ+δ
    let f := cappedPot (mixSoft (mixW M)) M c H
    FiniteSpectrum f 3 ∧ ∃ X : Points 8, regularMin f X ∧ HasType X C2 [2,2,2,2]

-- TASK M545 | 退化二阶系数下仍保留半转 | 8.6，固定原势的有限罚项对称性 | M507,M534,M535,M537 | 普通 | 当二阶系数退化而端点选择不能使用时，只要求保留半转。把驻点方程投向严格可行的基准点，先控制步距一边的罚项力总量，再由法向方程控制步距二边的各自权重。沿构型与半转像的连线，用奇方向正曲率及指数单调性吸收误差，迫使反对称分量为零。阈值随固定原势与放宽量变化。
def M545 : Prop :=
  ∀ (k : ℕ) (f : ℝ → ℝ) (c : ℝ), FiniteSpectrum f k → 0 < c →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop,
      ∀ X : Points 8, Minimum (dot (cappedPot f (codeQ+δ) c H)) X → HasHalfTurn X

def quarticData (f : ℝ → ℝ) : ℝ × ℝ :=
  let J := cfLine 4 f codeQ
  let u := J id 0 0
  let v := J id id 0 - 2*u
  let d := cfLine 2 f codeQ 0 0 id
  let c := (J id id (fun t => t^2) - J id id (fun t => -t^2))/2
  let r := v - c^2/(4*d)
  ((2*u+r)/16, (12*u-2*r)/16)

def scaledAtom (s t : ℝ) := Real.exp (s * (t-codeQ)) / s
def criticalMix (p t : ℝ) :=
  let a := fun s => heightCoef (scaledAtom s) codeQ
  scaledAtom (1/10) t - (1-p)*a (1/10)/a 5 * scaledAtom 5 t - p*a (1/10)/a 200 * scaledAtom 200 t

-- TASK M546 | 八点第二临界指数的偏移与四次系数 | 8.7、D.4.3，纯临界势 | M536 | 大数值 | 扭转角按高度变化的二次量计。沿单高度、等高度、纯扭转及带相反二次扭转的等高度五条曲线分别求导，得到完成平方前的各系数。消去扭转后验证两项四次系数的符号和严格数值范围。另求原二次系数对上界与原指数的偏导，验证零点的移动速度。参照 cert/near/near.py 的 edges8、quartic。
def M546 : Prop :=
  let f := softExp eightT2
  let a := deriv (heightCoef f) codeQ
  let b := deriv (fun s => heightCoef (softExp s) codeQ) eightT2
  let ab := quarticData f
  0 < a ∧ 0 < b ∧ -44.9790 < -a/b ∧ -a/b < -44.9789 ∧
    -0.78840 < ab.1 ∧ ab.1 < -0.78838 ∧ 7.11667 < ab.2 ∧ ab.2 < 7.11669

-- TASK M547 | 两组混合谱改变四次项的符号 | 8.7、D.4.3，混合临界势 | M535 | 大数值 | 使用平移后归一化的十分之一、五、二百三个原子。先验证各高度二次系数的符号及正权抵消关系。对两种指定比例，先分别合成原始高度、扭转和耦合系数，再完成平方，验证得到的严格数值区间。非线性消元不能放在合并谱之前。参照 cert/near/near.py 的 quartic 及两种比例的区间断言。
def M547 : Prop :=
  (∀ p : ℝ, 0 < p → p < 1 → FiniteSpectrum (criticalMix p) 3 ∧
    heightCoef (criticalMix p) codeQ = 0) ∧
  (let a := quarticData (criticalMix (1/20))
   0.34198 < a.1 ∧ a.1 < 0.34199 ∧ 1.11095 < a.2 ∧ a.2 < 1.11096) ∧
  (let a := quarticData (criticalMix (1/5))
   1.28404 < a.1 ∧ a.1 < 1.28405 ∧ 2.36729 < a.2 ∧ a.2 < 2.36730)

def squareCost (ℓ a b P Q : ℝ) := ℓ*(P+Q) + a*(P^2+Q^2) + b*P*Q
def phasePoint (ℓ a b : ℝ) : ℝ × ℝ :=
  if a < 0 then
    if -a < ℓ then (0,0) else if -a-b < ℓ then (1,0) else (1,1)
  else if 2*a < b then
    if 0 < ℓ then (0,0) else if -2*a < ℓ then (-ℓ/(2*a),0) else if -b < ℓ then (1,0)
    else if -b-2*a < ℓ then (1,-(ℓ+b)/(2*a)) else (1,1)
  else
    let y := min 1 (max 0 (-ℓ/(2*a+b)))
    (y,y)

def strictPhase (ℓ a b : ℝ) : Prop :=
  (a < 0 ∧ 0 < b ∧ ℓ ≠ -a ∧ ℓ ≠ -a-b) ∨
  (0 < a ∧ 2*a < b ∧ ℓ ≠ 0 ∧ ℓ ≠ -2*a ∧ ℓ ≠ -b ∧ ℓ ≠ -b-2*a) ∨
  (0 < a ∧ -2*a < b ∧ b < 2*a ∧ ℓ ≠ 0 ∧ ℓ ≠ -(2*a+b))

-- TASK M548 | 正方形上四次极限模型的极小者 | 8.7，正方形上的全局极小化 | - | 普通 | 以两个平方坐标之和与差重写代价。固定和时，若差的二次项为正则取对角，为负则取边界。余下至多两个一元二次函数，逐段比较端点和区间内的凸顶点。对列出的三种系数范围，证明指定代表及交换恰是全部极小点。相变端点可能并列或曲率消失，故在这里明确剔除。
def M548 : Prop :=
  ∀ ℓ a b : ℝ, strictPhase ℓ a b → ∀ P Q : ℝ, P ∈ Set.Icc (0:ℝ) 1 → Q ∈ Set.Icc (0:ℝ) 1 →
    ((∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      squareCost ℓ a b P Q ≤ squareCost ℓ a b x y) ↔
      (P,Q) = phasePoint ℓ a b ∨ (Q,P) = phasePoint ℓ a b)

def phaseType (X : Points 8) (p : ℝ × ℝ) : Prop :=
  if p.1 = 0 then HasType X D4d [8]
  else if p.2 = 0 then HasType X D2 [4,4]
  else if p.1 = p.2 then HasType X C2v [4,2,2] else HasType X C2 [2,2,2,2]

-- TASK M549 | 第二临界指数附近严格相区的延拓 | 8.7，严格相区 | M507,M509,M512,M534,M535,M537,M546,M547,M548 | 普通 | 以指数或混合谱中的一个正权重调节高度二次项，用扭角方向的严格凸性先得到二阶尺度。证明能量和约束在缩放后连同二阶导数收敛，边界用向内收缩得到可行逼近。对每个严格相区核实活跃面的正乘子和自由方向的正曲率，分给半转互换的边后执行有限罚项延拓。纯谱保持单原子，混合谱保持三个指定原子。
def M549 : Prop :=
  ∀ (f : ℝ → ℝ) (ℓ c : ℝ), 0 < c →
    (f = softExp eightT2 ∨ f = criticalMix (1/20) ∨ f = criticalMix (1/5)) →
    let ab := quarticData f
    strictPhase ℓ ab.1 ab.2 →
      ∃ g : ℝ → ℝ → ℝ,
        ((f = softExp eightT2 ∧ ∃ s, Tendsto s (𝓝[>] (0:ℝ)) (𝓝 eightT2) ∧ ∀ δ, g δ = softExp (s δ)) ∨
         (f ≠ softExp eightT2 ∧ ∃ w, Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) ∧ ∀ δ t, g δ t = f t + w δ * scaledAtom 5 t)) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), heightCoef (g δ) (codeQ+δ) = 2*ℓ*(eightL*δ)^2 ∧
          (∃ k, FiniteSpectrum (g δ) k) ∧ ∀ᶠ H in atTop, ∃ X : Points 8,
            regularMin (cappedPot (g δ) (codeQ+δ) c H) X ∧ phaseType X (phasePoint ℓ ab.1 ab.2)

-- TASK M550 | 八点约束曲线三处的内积组分离和秩 | 8.8，曲线三点 | M538 | 普通 | 取左端、中点、右端三组参数。逐一求对内弦与远端跨环弦的一阶变化，在正放宽量时区分实际内积组。中点用二部图的一棵生成树控制三个相对方位，左端用单个角导数，右端用两个角的行列式。严格间隔和非零子式连续保持，故结论要覆盖同一完整类型内足够近的点，供罚项分支使用。
def M550 : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), let M := codeQ+δ
    ∃ r : ℝ, 0 < r ∧ ∀ X : Points 8, Configuration X →
      (HasType X C2v [4,2,2] → dist (shape X) (shape (alongCurve M 0)) < r → EdgeRank X 4) ∧
      (HasType X C2 [2,2,2,2] → dist (shape X) (shape (alongCurve M (curveV M/2))) < r → EdgeRank X 7) ∧
      (HasType X D2 [4,4] → dist (shape X) (shape (alongCurve M (curveV M))) < r → EdgeRank X 4)

-- TASK M551 | 正方反棱柱高度的独立内积组 | 8.8，反棱柱 | M534 | 普通 | 在平方高度略高于八点编码的反棱柱上，同环相邻边的内积恰为平方高度，与跨环近端弦不再相同，和另两组弦仍有间隔。直接求该组沿高度变化的微分得到非零数。利用同一完整群在此处的局部参数只有高度，把计算推广到足够近的同类型构型。不能在两组接触仍重合的编码点混用组和。
def M551 : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ r : ℝ, 0 < r ∧ ∀ X : Points 8, Configuration X →
    HasType X D4d [8] → dist (shape X) (shape (antiprism (codeQ+δ))) < r → EdgeRank X 1

-- TASK M552 | 八点正方反棱柱的一维相对开集 | 8.8，定理 8.1 的开集 | M109,M505,M507,M536,M539,M543,M551 | 普通 | 选高于第二临界指数的固定参数，使约束极小者为指定平方高度的正方反棱柱。对固定放宽量将罚项指数增至使真实极小点落在秩一的类型邻域，再用唯一性、非退化性及一维几何上界取得相对开集。这里使用编码邻域的直接证据，无须依赖对数势的全空间唯一性或后文的小谱结论。
def M552 : Prop :=
  OpenPart 8 D4d [8] 1

-- TASK M553 | 八点二面体旋转群的四维相对开集 | 8.8，定理 8.1 的开集 | M108,M505,M507,M536,M539,M543,M550 | 普通 | 在第一临界指数左侧取固定正指数，约束曲线的右端是唯一最低全等类。全局定位保证有限罚项分支可取得足够靠近这一代表的构型。核实两条独立对内高度及两方位差的分组秩为四，结合几何上界与开集判据得到整个类型内的开集。两组各有四个不同点，点群只含保向变换。
def M553 : Prop :=
  OpenPart 8 D2 [4,4] 4

-- TASK M554 | 八点双镜面类型的四维相对开集 | 8.8，定理 8.1 的开集 | M108,M505,M507,M536,M539,M543,M550 | 普通 | 在两个临界指数之间固定一个原指数，此时约束曲线的左端取得最低值。由有限罚项延拓得到唯一非退化构型，选足够大的罚项指数，使三个高度及下层方位角的分组微分仍独立。用同类型的几何上界得到四维开集。明确下环有一个四点轨道，上环有两个二点轨道，不涉及四个二点轨道的类型。
def M554 : Prop :=
  OpenPart 8 C2v [4,2,2] 4

-- TASK M555 | 八点手性半转的七维相对开集 | 8.8，定理 8.1 的开集 | M107,M505,M507,M541,M544,M550 | 普通 | 用两原子调权使约束曲线中点成为唯一最低者，加入第三个原子解除内积上界。对固定小放宽量，取足够大罚项指数使真实构型保留中点的七个独立分组方向。利用手性半转族的七维几何上界应用开集判据。这里三原子给出的是一个基准点，实现其邻域内其他形状时允许增加正谱原子。
def M555 : Prop :=
  OpenPart 8 C2 [2,2,2,2] 7

def bestPrismHeight (f : ℝ → ℝ) (h : ℝ) : Prop :=
  h ∈ Set.Ico (0:ℝ) 1 ∧
    ∀ z ∈ Set.Ico (0:ℝ) 1, Energy (dot f) (antiprism h) ≤ Energy (dot f) (antiprism z)

-- TASK M556 | 反棱柱族内单指数的高度参数化 | 8.9，单指数高度 | M205,M446 | 普通 | 先在反棱柱族内用严格凸性求每个正指数对应的唯一最佳平方高度。反过来固定高度，按四组内积从小到大排列，把高度导数视作指数变量的指数和。原点为单零点，正半轴首尾异号，结合按重数计的零点上界得到唯一正根。由此推出连续、严格递减和满射。这里只比较族内能量。
def M556 : Prop :=
  ∃ h : ℝ → ℝ, ContinuousOn h (Set.Ioi 0) ∧ StrictAntiOn h (Set.Ioi 0) ∧
    h '' Set.Ioi 0 = Set.Ioo codeQ (1/3) ∧
    ∀ s : ℝ, 0 < s → ∀ z, bestPrismHeight (expPot s) z ↔ z = h s

def logHeight := (2 * Real.sqrt 58 - 13)/7
def rieszNormal (p t : ℝ) :=
  if p = 0 then - Real.log (1-t) else ((1-t)^(-p)-1)/p

-- TASK M557 | 对数势与正 Riesz 势的八点全空间唯一性 | 8.9，Kryvonos、Liehr 与 Taylor 定理 1.2 | M592,M593,M594,M595 | 普通 | 先取每个指数在反棱柱族内的最低高度。参数为零时使用对数比较，正参数时用 Riesz 比较。任一全局最低者与该高度的能量相等，分别应用对应的等号定理，得到全等唯一性。各项均需要 Lean 证明。
def M557 : Prop :=
  ∀ p : ℝ, 0 ≤ p → ∃ h ∈ Set.Ioo (0 : ℝ) 1, UniqueMin (rieszNormal p) (antiprism h)

-- TASK M558 | 对数极限和正指数无穷远的高度 | 8.9，两个极限 | M519,M557 | 普通 | 在反棱柱四类内积上代入对数导数，解出唯一临界平方高度。正参数的归一化势逐点不小于负对数，在远离碰撞的紧区间上一致收敛，故极小者不会趋向重合。利用全局唯一性得到高度连续性。参数趋向正无穷时以最优编码比较，从一条最坏边推出最大内积收敛，再由唯一性识别高度。
def M558 : Prop :=
  ∃ h : ℝ → ℝ, h 0 = logHeight ∧ ContinuousOn h (Set.Ici 0) ∧
    Tendsto h atTop (𝓝 codeQ) ∧ ∀ p : ℝ, 0 ≤ p →
      h p ∈ Set.Ioo (0:ℝ) 1 ∧ UniqueMin (rieszNormal p) (antiprism (h p))

-- TASK M559 | 对数极小者的十三维二次型 | 8.9、D.4，对数二阶变分 | M125,M558 | 大数值 | 在交替标号下固定两个独立上层高度及一个方位，先证这三个约束确实消除全部旋转，再计算余下十三个坐标的二次型。参照 cert/near/near.py 的 log_check，核对交替标号和公共反棱柱标号之间的置换、对角与交叉项系数及所有消元主元为正。结论对每个非旋转切向量成立。
def M559 : Prop :=
  Nondegenerate (rieszNormal 0) (antiprism logHeight)

-- TASK M560 | 反棱柱高度越过对数极限的全局实现 | 8.9，正谱延拓 | M201,M556,M558,M559 | 普通 | 在对数极小者处加入小正指数，利用碰撞能量下界与旋转商二次型正定，使唯一极小分支持续存在。由高度驻点方程求新权重导数，选取小指数令高度增加。再把对数替为足够小正参数的幂律势，以连续性覆盖原极限右侧的一段区间。对数本身只在极限中使用，实现势仍须满足正半轴上的完全单调性。
def M560 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Set.Ioo codeQ (logHeight+ε), Realizable (antiprism h)

def smallMeasure (μ : Measure ℝ) (ε : ℝ) : Prop := PosMeasure μ ∧ μ (Set.Ioi ε) = 0
def atomMoment (μ : Measure ℝ) (k : ℕ) := (∫ s, s^k ∂μ) / (k.factorial : ℝ)
def softRemainder (μ : Measure ℝ) (X : Points 8) :=
  (Energy (dot (Laplace μ)) X - ∑ j ∈ Finset.range 5, atomMoment μ j * moment X j) / atomMoment μ 4

-- TASK M561 | 小支撑正谱的一致矩展开 | 8.10，截断余项 | M124,M202 | 普通 | 对任意正谱只限制支撑上端，先由正测度在正半轴非零得到各系数均严格为正和相邻两个系数比界。用单指数余项逐阶积分，除以第四阶系数后，任意固定阶坐标导数都由支撑上端的常数倍控制。常数不能依赖总质量或最小支撑点，连续谱及向零聚集的无限原子也要包括在内。
def M561 : Prop :=
  (∀ (μ : Measure ℝ) (ε : ℝ), 0 < ε → smallMeasure μ ε → ∀ j : ℕ,
    0 < atomMoment μ j ∧ atomMoment μ (j+1) ≤ ε * atomMoment μ j / (j+1 : ℝ)) ∧
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      smallMeasure μ ε → ∀ X : Points 8, UnitPoints X →
        ‖iteratedFDeriv ℝ j (softRemainder μ) X‖ ≤ C * ε

def prismMomentRank (r : ℕ) : ℕ :=
  let X := antiprism (1/3)
  let rows := fun h : (j : Fin (r+1)) × (Fin j.val → Fin 3) =>
    fun v : {w : Points 8 // Tangent X w} =>
      deriv (fun t => ∑ i, ∏ j, sphericalPath X v.1 t i (h.2 j)) 0
  Module.finrank ℝ (Submodule.span ℝ (Set.range rows))

-- TASK M562 | 八点三设计处各阶矩微分的秩 | 8.10，矩微分 | M125 | 普通 | 在两层正方形上以高度和方位的微分表达三阶以内所有坐标矩。利用各层常数、余弦、正弦与交替符号的独立性，先解质心和二阶矩共八个独立条件。减去水平轴旋转后，三阶条件迫使两层各自仅剩共同方位，故累计秩为十二。秩计算包含全部重复的张量指标，零次常数行无贡献。
def M562 : Prop :=
  prismMomentRank 1 = 3 ∧ prismMomentRank 2 = 8 ∧ prismMomentRank 3 = 12

-- TASK M563 | 小支撑极小者向交错双正方形集中 | 8.10，紧性与扭角 | M121,M122,M333,M422,M561 | 普通 | 用质心、无迹二阶矩和三阶张量的三个平方和表示低阶损失，与平方高度为三分之一的交错双正方形比较。系数比迫使任意极限都为三设计，且四阶幂矩不超过参照。由三设计分类恢复双正方形，利用扭角代价识别唯一几何极限。结论在所有支撑于指定小区间的非零正谱上一致成立。
def M563 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ μ, smallMeasure μ ε →
    ∀ X : Points 8, Minimum (dot (Laplace μ)) X → dist (shape X) (shape (antiprism (1/3))) < r

-- TASK M564 | 任意小支撑正谱的八点全局极小者 | 8.10，定理 8.2 前半 | M204,M501,M514,M561,M562,M563,M201 | 普通 | 选质心与无迹二阶矩的八个分量为强罚项坐标，三阶张量再取四个独立补充分量，最后一个坐标沿双正方形曲线取真实扭角。证明整条曲线三阶矩消失，四阶扭角曲率为正。用多阶罚项判据排除趋于此点的两条最低分支，保留正定性与完整群，反证得到与谱质量无关的统一上界。
def M564 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ μ, smallMeasure μ ε → ∃ h ∈ Set.Ioo (0:ℝ) 1,
    regularMin (Laplace μ) (antiprism h) ∧ HasType (antiprism h) D4d [8]

-- TASK M565 | 三分之一左邻域的单指数全局实现 | 8.10，定理 8.2 后半 | M556,M564 | 普通 | 将小支撑结论专用于一个正原子，得到全空间唯一极小者属于反棱柱族。它的平方高度必须和族内优化所得高度相同。单指数的最佳高度连续且严格递减，指数从正侧趋于零时其极限为三分之一，因此覆盖一个完整左邻域。上端点不在结论中，每个高度允许使用不同的正指数。
def M565 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ h ∈ Set.Ioo (1/3-η) (1/3), ∃ s : ℝ, 0 < s ∧
    regularMin (expPot s) (antiprism h)

def designForce (H : ℝ) := cappedPot (fun _ => 0) qRef 1 H
def designMix (H M t : ℝ) :=
  let ε := 1/M^2
  2*M/ε^2 * Real.exp (ε*t) + designForce H t

-- TASK M566 | 七点二设计内的指数罚项 | 8.11，设计截面 | M310,M320,M322,M325,M507,M509,M512 | 普通 | 在七点二设计中以参照设计的最大内积为上界，其唯一可行全等类已知。四条接触边微分之和为零且共同核只有旋转，故罚项判据可取相容向量为零。证明完整群在设计切空间无非零固定方向，使实际最低点仍为参照。给出商距离平方的严格能量增长，作为随后解除设计约束的切向正定性。
def M566 : Prop :=
  ∀ᶠ H in atTop, ∃ c : ℝ, 0 < c ∧ ∀ X : Points 7, design7 X →
    Energy (dot (designForce H)) reference7 + c * dist (shape X) (shape reference7)^2 ≤
      Energy (dot (designForce H)) X

-- TASK M567 | 七点两指数的唯一全局极小类和分组秩 | 8.11，定理 8.3 前半 | M122,M124,M309,M320,M501,M514,M566 | 普通 | 先固定设计截面上的大指数，再令小指数为新增参数的负二次幂。减去常数后求出质心和二阶矩的两个不同罚项系数，验证其余项按二阶导数范数趋于零。紧性和罚项判据给全空间唯一性及非退化性。利用参照处八组内积的严格间隔，保留两个高度与一个水平平方坐标的独立分组。
def M567 : Prop :=
  ∀ᶠ H in atTop, ∀ᶠ M in atTop, 0 < 1/M^2 ∧ 1/M^2 < H ∧
    FiniteSpectrum (designMix H M) 2 ∧ attainedRank 7 (designMix H M) C2v [1,2,4] 3

-- TASK M568 | 七点双镜面类型的三维相对开集 | 8.11，定理 8.3 后半 | M108,M505,M567 | 普通 | 从前一结论中先后选取有限实参数，确保两个指数确实不同且权重都正。将唯一非退化最低类、三个独立的内积分组和双镜面完整类型上界一起代入开集判据。核对轴上一点、镜面上一对和一般位置四点的轨道大小。三维表示形状空间内的维数，允许另加正原子以获得完整的相对开集。
def M568 : Prop :=
  OpenPart 7 C2v [1,2,4] 3

def thresholdPot (s t : ℝ) := if s = 0 then t^2 else 2/s^2 * (Real.exp (s*t)-1-s*t)
def smallPath (s : ℝ → ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ s ε) ∧
  Tendsto (fun ε => (s ε)^2/ε^3) (𝓝[>] (0 : ℝ)) (𝓝 0)
def centerCap (q : ℝ) (X : Points 8) : Prop := Configuration X ∧ Centered X ∧ MaxLe X q
def centerCapMin (s q : ℝ) (X : Points 8) : Prop :=
  centerCap q X ∧ ∀ Y, centerCap q Y →
    Energy (dot (thresholdPot s)) X ≤ Energy (dot (thresholdPot s)) Y

-- TASK M569 | 八点近阈值极小者的矩上界与极限 | 8.12.1，定理 8.4 的定位 | M121,M122,M124,M347,M351 | 普通 | 以两组符号坐标的等号构型为比较点。计算其三阶张量，仅三个坐标指标各异的分量可能非零，平方和为放宽量的三次量。小指数展开后用三阶余量非负及四阶以后统一估计，证明每个极小者的二阶幂矩不超过参照值加低于三次的误差。紧性与二设计分类给出两层正方形极限，指数可以反复取零。
def M569 : Prop :=
  ∀ s, smallPath s → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    let q := 1/3-ε
    (∃ X, centerCapMin (s ε) q X) ∧ ∀ X, centerCapMin (s ε) q X →
      moment X 2 ≤ 20/3 + boundZ q + η*ε^3 ∧
        ∃ Y : Points 8, Configuration Y ∧ Squares Y ∧ dist (shape X) (shape Y) < η

def ringShift (X : Points 8) (i : Fin 2) (j : Fin 4) : E :=
  X ⟨4*i.val + j.val, by omega⟩
def ringDev (R : Points 4) (u : E) : ℝ :=
  let v := (1/4:ℝ) • (R 0 - R 1 + R 2 - R 3)
  4*(‖v‖^2 + ⟪v,u⟫^2) + (⟪R 0 - R 2,u⟫^2 + ⟪R 1 - R 3,u⟫^2)/2
def refFrameError (X : Points 8) (u : E) (q : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (vFrame X a b -
    ((if a = b then 4*(1-q) else 0) + (12*q-4)*u a*u b))^2

-- TASK M570 | 双四边形的二阶矩精确恒等式 | 8.12.2，层内边与框架误差 | M122 | 普通 | 沿两组四点的均值轴计算每层的四条邻边和、交替向量以及两条对角线的高度差。得到轴向框架偏差等于形变项减去八条边缺额。以平方高度等于内积上限的双正方形为基准，把框架误差平方展开，迹为零确定交叉项。这里任取两组有序四点，尚不要求每组为正方形或各自中心化。
def M570 : Prop :=
  ∀ (X : Points 8) (q h : ℝ) (u : E), UnitPoints X → Centered X → ‖u‖ = 1 →
    (∑ j, ringShift X 0 j) = (4*h) • u →
    let s := ∑ i, ∑ j : Fin 4, (q - ⟪ringShift X i j,ringShift X i (j+1)⟫)
    let Q := ∑ i, ringDev (ringShift X i) u
    (∑ i, ⟪X i,u⟫^2) - 8*q = Q-s ∧
      moment X 2 - (20/3+48*(1/3-q)^2) = refFrameError X u q/2 + 12*(1/3-q)*(s-Q)

def cubeSigns : Fin 8 → Vec 3 :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1],
    ![-1,-1,-1], ![-1,1,1], ![1,-1,1], ![1,1,-1]]
def cubeRep : Points 8 := fun i =>
  let c := cubeSigns i
  (1 / Real.sqrt 3) • xyz (c 0) (c 1) (c 2)

-- TASK M571 | 非零极限扭角的排除 | 8.12.2，层内局部逆 | M569,M570 | 普通 | 在极限正方形每层改用四个邻边内积、横向和、交替高度和起始方位。证明八个坐标微分独立，将邻边改至上限时位移由总缺额控制。两层若极限扭角非零，水平无迹矩的两列独立，形变负项被框架误差与缺额吸收，所得下界比参照多出严格的三次量。由此迫使所有最低类趋于立方体。
def M571 : Prop :=
  ∀ s, smallPath s → ∀ r : ℝ, 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ X, centerCapMin (s ε) (1/3-ε) X → dist (shape X) (shape cubeRep) < r

def cubeSection (X : Points 8) : Prop :=
  ∀ a b : Fin 3, ∑ i, cubeSigns i a * X i b = ∑ i, cubeSigns i b * X i a
def cubeVel (v : Points 8) : Prop := Tangent cubeRep v ∧ Centered v ∧ cubeSection v
def cubeRow (a : Fin 3) (v : Points 8) (i : Fin 4) :=
  edgeD cubeRep v ⟨i.val, by omega⟩ ⟨4 + (i.val ^^^ (a.val+1)) % 4, by omega⟩

def cubeRowsRank : ℕ :=
  let rows := fun p : Fin 3 × Fin 4 => fun v : {w : Points 8 // cubeVel w} => cubeRow p.1 v.1 p.2
  Module.finrank ℝ (Submodule.span ℝ (Set.range rows))

-- TASK M572 | 立方体十二边及组内差的微分秩 | 8.12.3，符号函数 | M129 | 普通 | 用八个符号三元组标出立方体，正奇偶两组各四点，按翻转哪个坐标给十二边分组。逐点速度先乘相应坐标符号，再在八个正交符号函数上展开。切向、质心与旋转截面条件消去冗余，十二边总秩为八。任意两组差加非对角框架微分可消掉六个非固定方向，剩余速度须为按奇偶组共用的坐标变化。
def M572 : Prop :=
  cubeRowsRank = 8 ∧ ∀ (v : Points 8) (k : Fin 3), cubeVel v →
    (∀ a, a ≠ k → ∀ i, cubeRow a v i = cubeRow a v 0) →
    (∀ a b : Fin 3, a ≠ b → (∑ i, (cubeRep i a * v i b + v i a * cubeRep i b)) = 0) →
    ∀ i j, (i.val < 4 ↔ j.val < 4) → ∀ a, cubeSigns i a * v i a = cubeSigns j a * v j a

def paritySq (X : Points 8) (k : Fin 2) (a : Fin 3) :=
  let m := fun b : Fin 3 => ∑ j : Fin 4, cubeSigns ⟨4*k.val+j.val, by omega⟩ b * ringShift X k j b
  (m a)^2 / ∑ b, (m b)^2
def cubeA (X : Points 8) : Vec 3 := fun a => paritySq X 0 a + paritySq X 1 a - 2/3
def cubeD (X : Points 8) : Vec 3 := fun a => paritySq X 0 a - paritySq X 1 a
def parityProjection (X : Points 8) : Points 8 := fun i =>
  let v := fun a => cubeSigns i a * Real.sqrt (paritySq X (if i.val < 4 then 0 else 1) a)
  xyz (v 0) (v 1) (v 2)
def nearCube (Y : Points 8) (r : ℝ) := cubeSection Y ∧ dist Y cubeRep < r

-- TASK M573 | 立方体附近变形的两个尺度 | 8.12.3，中间尺度 | M570,M571,M572 | 普通 | 通过极分解选择靠近立方体的中心化截面代表。按奇偶组取带符号坐标平均并归一化，作为固定构型的投影。由组内差控制非固定偏移。若两组平方坐标之差大于平方根尺度，归一化后只可能有一分量为零，其余相反。这对应两层反向转动，重新套用层内吸收估计产生矛盾。结论对所有极小者一致。
def M573 : Prop :=
  ∀ s, smallPath s → ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ X, centerCapMin (s ε) (1/3-ε) X →
      ∃ Y : Points 8, shape X = shape Y ∧ nearCube Y (C*Real.sqrt ε) ∧
        ‖cubeD Y‖ ≤ C*Real.sqrt ε ∧ ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C*ε

-- TASK M574 | 二阶比较消去非固定方向 | 8.12.4，二阶极限 | M356,M569,M572,M573 | 普通 | 在有界的缩放坐标中取收敛子列。把构型投到奇偶两组各自中心化的固定子空间，内积上界仅多出非固定偏移的二次量。由四点组的矩下界及原能量上界，缩放后的三项平方和必须等于六，非对角框架变化消失。利用退化三角形的等号确定至少两组缺额为高阶量，再用联合秩令非固定偏移小于一阶。
def M574 : Prop :=
  ∀ s, smallPath s → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ X, centerCapMin (s ε) (1/3-ε) X →
      ∃ Y : Points 8, shape X = shape Y ∧ nearCube Y η ∧
        dist Y (parityProjection Y) < η*ε ∧ |(∑ i, (cubeA Y i/ε)^2) - 6| < η

-- TASK M575 | 三阶比较选定两组平方坐标 | 8.12.4，三阶极限 | M353,M569,M573,M574 | 普通 | 先排除某个两组平方坐标和不大于修正阈值两倍的情形，否则会失去全部三阶优势。对投影构型使用海伦式，控制更换阈值的误差，推出三分量乘积下界。与零和及平方和为六合用，三次多项式实根条件迫使乘积为二。交换坐标和奇偶两组，恢复标准极限方向。非固定偏移的更高阶控制须同时保留。
def M575 : Prop :=
  ∀ s, smallPath s → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ X, centerCapMin (s ε) (1/3-ε) X →
      ∃ Y : Points 8, shape X = shape Y ∧ nearCube Y η ∧
        dist Y (parityProjection Y) < η*ε ∧
        ‖(1/ε) • cubeA Y - ![-1,-1,2]‖ < η ∧
        ‖(1/Real.sqrt ε) • cubeD Y - (2/Real.sqrt 3) • ![-1,-1,2]‖ < η

def allCubeContacts (X : Points 8) (q : ℝ) : Prop :=
  X = parityProjection X ∧ ∀ i j, ⟪cubeRep i,cubeRep j⟫ = 1/3 → ⟪X i,X j⟫ = q

-- TASK M576 | 恢复十二条真实接触边 | 8.12.5，恢复等式 | M572,M575 | 普通 | 以三个组平均缺额、零和平面内的方向角和六个非固定变量作局部坐标。证明缩放变换可逆，能量对三个缺额的偏导均有一致正下界。投影到固定子空间时，负缺额的总量只为二次误差，沿线段将缺额归零所得下降超过投影代价。故非固定分量和全部缺额严格为零，余下十六条边仍有余量。
def M576 : Prop :=
  ∀ s, smallPath s → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ X, centerCapMin (s ε) (1/3-ε) X →
      ∃ Y : Points 8, shape X = shape Y ∧ nearCube Y η ∧ allCubeContacts Y (1/3-ε) ∧
        ‖(1/Real.sqrt ε) • cubeD Y - (2/Real.sqrt 3) • ![-1,-1,2]‖ < η

-- TASK M577 | 接触曲线上的三次差与角度曲率 | 8.12.5，角变量 | M124,M351,M575,M576 | 普通 | 恢复十二边后，海伦式取等，二阶矩相对参照的差可精确表示成三分量乘积差。用零和平面的正交基参数化方向，把能量差除以阈值距离的三次方，证明其连同前两阶角导数收敛到六倍角余弦给出的函数。三阶张量修正和小指数余项也需在同一尺度估计。由交换对称得到零角驻点及邻域内严格凸性。
def M577 : Prop :=
  ∀ s, smallPath s → ∃ r : ℝ, 0 < r ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    let q := 1/3-ε
    ∃ γ : ℝ → Points 8, ContDiffOn ℝ 2 γ (Set.Ioo (-r) r) ∧ AsZ (γ 0) q ∧
      ∀ θ ∈ Set.Ioo (-r) r, centerCap q (γ θ) ∧ allCubeContacts (γ θ) q ∧
        (∃ ρ : ℝ, 0 < ρ ∧ cubeD (γ θ) = ρ •
          ((Real.cos θ / Real.sqrt 6) • ![-1,-1,2] + (Real.sin θ / Real.sqrt 2) • ![1,-1,0])) ∧
        0 < iteratedDeriv 2 (fun t => Energy (dot (thresholdPot (s ε))) (γ t)) θ

-- TASK M578 | 一般中心化八点的精确极小类 | 8.12.1、8.12.5，定理 8.4 | M351,M356,M569,M576,M577 | 普通 | 合并极限方向、十二条接触边与角向严格凸性，在角度零处用轴交换对称得到唯一最低者。将两组平方坐标和乘积还原为指定两根，反向验证所有正交像与重标号都取等。对任意符合渐近条件的非负指数路径统一覆盖，包括恒为零和沿子列为零；不允许预设任一四点组的和为零。
def M578 : Prop :=
  ∀ s, smallPath s → ∀ᶠ ε in 𝓝[>] (0 : ℝ), let q := 1/3-ε
    (∃ X, centerCapMin (s ε) q X) ∧ (∀ X, centerCapMin (s ε) q X ↔ AsZ X q) ∧
      ∀ X Y, centerCapMin (s ε) q X → centerCapMin (s ε) q Y → shape X = shape Y

-- TASK M579 | 不预设四点分组的二阶矩极值 | 8.12.1，定理 8.4 零指数 | M122,M351,M578 | 普通 | 专取恒零指数路径，按分段定义直接恢复二次势，避免对零作除法或误用完全单调势。由参照构型的框架计算求出精确二阶幂矩，再把全部最优构型与其全等类双向对应。结论覆盖固定质心和内积上界下所有互异八点，阈值本身的多种彼此不全等的取等形状不在这一开区间内。
def M579 : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), let q := 1/3-ε
    (∃ X, centerCap q X ∧ moment X 2 = 20/3+12*(1/3-3*q^2)^2) ∧
      ∀ X, centerCap q X → 20/3+12*(1/3-3*q^2)^2 ≤ moment X 2 ∧
        (moment X 2 = 20/3+12*(1/3-3*q^2)^2 ↔ AsZ X q)

def activeAt (X : Points 8) (q : ℝ) : Set (Fin 8 × Fin 8) :=
  {p | p.1 < p.2 ∧ ⟪X p.1,X p.2⟫ = q}

def centeredContactRank (X : Points 8) (q : ℝ) : ℕ :=
  let rows := fun p : activeAt X q => fun v : {w : Points 8 // Tangent X w ∧ Centered w} =>
    edgeD X v.1 p.1.1 p.1.2
  Module.finrank ℝ (Submodule.span ℝ (Set.range rows))

def leftAtom (ε t : ℝ) :=
  let s := ε^((7:ℝ)/4)
  2/s^2 * Real.exp (s*t)
def centeredDouble (ε H : ℝ) := cappedPot (leftAtom ε) (1/3-ε) 1 H
def centeredTriple (ε H B t : ℝ) :=
  let ν := 1/B^2
  centeredDouble ε H t + (B/ν) * Real.exp (ν*t)

-- TASK M580 | 十二条活跃边在中心化截面的秩九 | 8.12.6，接触矩阵 | M351,M572,M576 | 普通 | 对给定双四点组的等号构型，先由四组不同内积的严格间隔认出十二条活跃边。三组平均内积对缩放缺额的微分独立，组内差对六个非固定方向的微分仍保持秩六。沿角度曲线全部内积约束不变，故中心化旋转商十维中恰有一维核。该矩阵既非满列秩也非满行秩，须单列相容性。
def M580 : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), let q := 1/3-ε
    ∀ X, AsZ X q → (activeAt X q).ncard = 12 ∧ centeredContactRank X q = 9

def centeredPositive (X : Points 8) (q : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ y : Points 8, Tangent X y ∧ Centered y ∧
    let w := fun i j => if i < j ∧ ⟪X i,X j⟫ = q then Real.exp (edgeD X y i j) else 0
    (∀ v, Tangent X v → Centered v → firstVar f X v +
      ∑ i, ∑ j, w i j * edgeD X v i j = 0) ∧
    ∀ v, Tangent X v → Centered v → ¬ Rotational X v →
      (∀ e ∈ activeAt X q, edgeD X v e.1 e.2 = 0) →
      0 < secondVar f X v + ∑ i, ∑ j,
        w i j * (2*⟪v i,v j⟫ - q*(‖v i‖^2+‖v j‖^2))

-- TASK M581 | 非满秩接触矩阵的对数乘子相容性 | 8.12.6，拉格朗日函数 | M125,M576,M577,M580 | 普通 | 取小指数为阈值距离的四分之七次方，先验证其平方除以阈值距离的三次方趋于零。每组四条边均分相应缺额偏导给出的正乘子，沿三个缺额坐标明确解出对数乘子的原像。用群平均消去非固定方向和质心乘子，角度曲线的严格正曲率给出接触核上的拉格朗日二次型正定。
def M581 : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), let q := 1/3-ε
    ∀ X, AsZ X q → centeredPositive X q (leftAtom ε)

def centeredRegular (f : ℝ → ℝ) (X : Points 8) : Prop :=
  Configuration X ∧ Centered X ∧
    (∀ Y : Points 8, Configuration Y → Centered Y →
      Energy (dot f) X ≤ Energy (dot f) Y ∧
      (Energy (dot f) X = Energy (dot f) Y → shape X = shape Y)) ∧
    ∀ v, Tangent X v → Centered v → ¬ Rotational X v → 0 < secondVar f X v

-- TASK M582 | 解除八点内积上限并保持中心化 | 8.12.6，第二个指数 | M501,M507,M512,M578,M580,M581,M583 | 普通 | 以阈值左侧指定指数应用定理 8.4，说明在中心化截面补回常数和一次项无损比较。固定阈值后用已构造的相容方向应用指数罚项局部定理，结合全局定位得到该截面中的唯一非退化最低类。由对称性保持完整群及两个四点轨道，要求实际构型趋于等号类，尚未对一般非中心化点作比较。
def M582 : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r : ℝ, 0 < r → ∀ᶠ H in atTop,
    ∃ X Z : Points 8, AsZ Z (1/3-ε) ∧ dist (shape X) (shape Z) < r ∧
      centeredRegular (centeredDouble ε H) X ∧ HasType X D2d [4,4]

-- TASK M583 | 两个四点轨道的高度微分 | 8.12.6，两个独立参数 | M351,M501 | 普通 | 写出两根平方高度的和、差及其一阶非零变化。两组各自的相邻边和对边内积共四类，在正阈值距离处彼此严格分离，也不同于跨组内积。由两个轨道的平方高度可独立变化，选取两类相邻边，其组和对高度的导数各为负四。给出同类型相邻构型的秩下界，同时验证等号类的完整点群。
def M583 : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, AsZ Z (1/3-ε) →
    HasType Z D2d [4,4] ∧ ∃ r : ℝ, 0 < r ∧ ∀ X : Points 8,
      Configuration X → HasType X D2d [4,4] → dist (shape X) (shape Z) < r → EdgeRank X 2

-- TASK M584 | 三指数势解除质心约束 | 8.12.6，定理 8.5 | M122,M124,M501,M514,M582,M583 | 普通 | 先固定小的阈值距离，再取充分大且有限的第二指数，最后令第三项的系数参数趋大。求出第三项的一次部分是质心平方的强罚项，后续误差连同二阶导数趋零。紧性将最低者定位到中心化解附近，利用多阶罚项判据、群保持和分组秩的稳定性得到唯一非退化最低类。明确三指数正且互异。
def M584 : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ H in atTop, ∀ᶠ B in atTop,
    0 < B ∧ 0 < 1/B^2 ∧ 1/B^2 < ε^((7:ℝ)/4) ∧ ε^((7:ℝ)/4) < H ∧
      FiniteSpectrum (centeredTriple ε H B) 3 ∧
      attainedRank 8 (centeredTriple ε H B) D2d [4,4] 2

-- TASK M585 | 八点对角镜面对称类型的二维相对开集 | 8.12.6，定理 8.5 的开集 | M108,M505,M584 | 普通 | 按前一题的参数次序选取一组严格正且有限的指数与权重，使用已证明的唯一最低性、旋转商正定性和两个独立分组微分。完整群与两个四点轨道确定所用的二维类型上界。将这些数据代入开集判据得到相对整个几何类型的非空开集，邻域内各点允许增加原子，不要求由同一组三指数实现。
def M585 : Prop :=
  OpenPart 8 D2d [4,4] 2

end Sphere.Tasks
