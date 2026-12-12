import SphereTasks.Part3
import Mathlib.Analysis.Convex.Function

noncomputable section
open scoped RealInnerProductSpace BigOperators ContDiff
open MeasureTheory
open Classical
namespace Sphere.Tasks
variable {n : ℕ}

def positiveShift (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ j, 0 < j → 0 < c j) ∧
    ∀ t ∈ D, HasSum (fun j => c j * (1+t)^j) (f t)

-- TASK M401 | 任意正谱的移位幂及导数 | 5.1、5.3 | M201,M202 | 普通 | 在负一处平移指数函数，以该点导数除以阶乘作为系数。在每个严格小于一的右端点控制谱积分，正次数的积分因正谱非零而严格正。以稍大但仍小于一的右端点控制导数级数；负一处直接按零次幂约定计算。允许常数项带任意符号，并保留一个系数序列同时给出函数与导数。
def M401 : Prop :=
  ∀ f, Spectrum f → ∃ c : ℕ → ℝ, (∀ j, 0 < j → 0 < c j) ∧
    ∀ t ∈ Set.Ico (-1 : ℝ) 1, HasSum (fun j => c j * (1+t)^j) (f t) ∧
      HasSum (fun j : ℕ => ((j : ℝ)+1)*c (j+1)*(1+t)^j) (deriv f t)

def edgePowerD (X v : Points n) (k : ℕ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1+dGram X i j)^k * edgeD X v i j
def combinedTest {m : ℕ} (X v : Points n) (Y : Fin m → Points n) (w : Fin m → ℝ) (k : ℕ) :=
  edgePowerD X v k + ∑ j, w j * (shiftSum X (k+1)-shiftSum (Y j) (k+1))/((k : ℝ)+1)

-- TASK M402 | 共同竞争者和切向速度 | 5.1，命题 5.1 | M401,M126 | 普通 | 固定一个切向速度和一张带非负权重的竞争构型表。把第零行起的逐次不等式分别乘以移位级数中对应阶导数的系数，再交换有限求和，常数项因点数相同消去。严格一行给出严格正和；极小者的一阶变分为零，所有带权能量差非正，矛盾。允许空竞争表或零速度，但不能随次数重选数据。
def M402 : Prop :=
  ∀ (n m : ℕ) (X v : Points n) (Y : Fin m → Points n) (w : Fin m → ℝ),
    Configuration X → Tangent X v → (∀ i, Configuration (Y i) ∧ 0 ≤ w i) →
    (∀ k, 0 ≤ combinedTest X v Y w k) → (∃ k, 0 < combinedTest X v Y w k) → ¬Realizable X

def truncPower {m : ℕ} (b t : Fin m → ℝ) (j : ℕ) (w : ℝ) :=
  ∑ i, b i * (max 0 (t i-w))^j

-- TASK M403 | 带符号权重的截断幂公式 | 5.2，式 (5.1) | - | 普通 | 对每个节点单独使用带积分余项的 Taylor 等式，把积分区间补至共同右端点，节点右侧利用截断幂为零。再按实权重作有限求和，交换积分并核对各阶阶乘。常数项取全部权重之和，重节点允许多次出现。这里使用全实轴光滑延拓表示闭区间上的测试函数，应用奇异势时只须在实际节点区间作延拓。
def M403 : Prop :=
  ∀ (m r : ℕ) (b t : Fin m → ℝ) (l u : ℝ) (f : ℝ → ℝ), 1 ≤ r → l ≤ u →
    (∀ i, t i ∈ Set.Icc l u) → ContDiff ℝ (r+1 : ℕ) f →
    (∑ i, b i * f (t i)) =
      (∑ j ∈ Finset.range (r+1), iteratedDeriv j f l / (j.factorial : ℝ) *
        (∑ i, b i*(t i-l)^j)) +
      (∫ w in Set.Icc l u, iteratedDeriv (r+1) f w * truncPower b t r w)/(r.factorial : ℝ)

-- TASK M404 | 截断幂的断点与导数 | 5.2，式 (5.2) | - | 普通 | 先逐点把普通幂按阈值两侧分开，计算二次及以上截断幂的导数，检查阈值等于节点时两侧一阶导数均为零。一次情形把相同节点的权重相加，仅在斜率跳增为正的断点及区间两端检查非负；两个受检点之间斜率只会下降，分段线性函数在端点弦之上。区间退化时直接用端点。
def M404 : Prop :=
  ∀ (m : ℕ) (b t : Fin m → ℝ),
    (∀ j : ℕ, 2 ≤ j → ∀ w : ℝ,
      HasDerivAt (truncPower b t j) (-(j : ℝ)*truncPower b t (j-1) w) w) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ w, truncPower b t j w =
      (∑ i, b i*(t i-w)^j)-(-1 : ℝ)^j*truncPower b (-t) j (-w)) ∧
    ∀ l u, l ≤ u → 0 ≤ truncPower b t 1 l → 0 ≤ truncPower b t 1 u →
      (∀ i, t i ∈ Set.Ioo l u → 0 < (∑ j ∈ Finset.univ.filter (fun j => t j = t i), b j) →
        0 ≤ truncPower b t 1 (t i)) → ∀ w ∈ Set.Icc l u, 0 ≤ truncPower b t 1 w

def qEight := antiprism (1/3)
def squareEnergy (f : ℝ → ℝ) (h : ℝ) :=
  8*f h + 4*f (2*h-1) + 8*f (-h+(1-h)/Real.sqrt 2) + 8*f (-h-(1-h)/Real.sqrt 2)
def ringEnergy (f : ℝ → ℝ) (a b : ℝ) :=
  let w := Real.sqrt (1-a^2)*Real.sqrt (1-b^2)
  3*(f a+f b+f ((3*a^2-1)/2)+f ((3*b^2-1)/2)+2*f (a*b+w/2)+f (a*b-w))

-- TASK M405 | 两个参照的内积与重数 | 5.3、5.5.1，式 (5.10) | - | 普通 | 将两种构型的能量分别按极点、同环和跨环边计重，利用相对角确定跨环两种余弦值。三角环允许两个任意有符号高度，正方反棱柱取平方高度；即使若干数值重合仍按原边的重数求和。另在指定高度核对七点二设计及八点三设计，验证正方反棱柱最大内积在规定范围内等于平方高度。
def M405 : Prop :=
  design7 ring7 ∧ Configuration qEight ∧ Design3 qEight ∧
  (∀ f a b, a ∈ Set.Icc (-1) 1 → b ∈ Set.Icc (-1) 1 → Energy (dot f) (triangles7 a b (Real.pi/3)) = ringEnergy f a b) ∧
  ∀ h : ℝ, 0 < h → h < 1 → Configuration (antiprism h) ∧
    (∀ f, Energy (dot f) (antiprism h) = squareEnergy f h) ∧
    (sqMin ≤ h → MaxEq (antiprism h) h)

def dividedSum {m : ℕ} (x : Fin m → ℝ) (w : ℝ → ℝ) :=
  ∑ i, w (x i)/(∏ j ∈ Finset.univ.erase i, (x i-x j))
def movingPoly {m : ℕ} (x : ℝ → Fin m → ℝ) (s t : ℝ) := ∏ i, (t-x s i)

-- TASK M406 | 实根运动与差商均值 | 5.3，式 (5.4) | - | 普通 | 对互异节点用 Lagrange 公式取插值多项式的首项，再对差反复使用 Rolle 定理求导数均值，单节点单独核对。对随参数移动的根，把根代回首一多项式求导，区分固定自变量的参数导数和变量方向导数。分母仅在根互异的参数点使用，重根端点在调用时由原函数和的连续性处理。
def M406 : Prop :=
  ∀ (m : ℕ) (x : ℝ → Fin (m+1) → ℝ) (s l u : ℝ) (w : ℝ → ℝ),
    Function.Injective (x s) → (∀ i, x s i ∈ Set.Icc l u) →
    (∀ i, DifferentiableAt ℝ (fun t => x t i) s) → ContDiff ℝ (m+1 : ℕ) w →
    (∃ ξ ∈ Set.Icc l u, dividedSum (x s) w = iteratedDeriv m w ξ / (m.factorial : ℝ)) ∧
    HasDerivAt (fun r => ∑ i, w (x r i))
      (-dividedSum (x s) (fun t => deriv w t * deriv (fun r => movingPoly x r t) s)) s

def cubicAt (f : ℝ → ℝ) (a b t : ℝ) :=
  let d := b-a
  let c := (f b-f a-d*deriv f a)/d^2
  let e := (deriv f b-deriv f a-2*d*c)/d^2
  f a+(t-a)*deriv f a+(t-a)^2*(c+e*(t-b))
def remPower (n : ℕ) (s a b t : ℝ) :=
  let F := fun x => (s*(1+x))^n
  F t - cubicAt F a b t

-- TASK M407 | 双重节点三次插值的余项 | 5.3，式 (5.3) | - | 普通 | 在两点同时匹配函数及一阶导数，直接核对三次式。对幂函数展开两组重复因子的倒数生成函数，消去高次项后余项为平方因子乘非负系数多项式。在较大节点右侧按平移量重新展开，得到非减与凸性，左侧截为零仍凸。对正指数则用四次 Rolle 证明非节点处严格正，端点为负一也有效。
def M407 : Prop :=
  ∀ (k : ℕ) (s a b : ℝ), 4 ≤ k → 0 < s → -1 ≤ a → a < b →
    let R := remPower k s a b
    (∀ t, -1 ≤ t → 0 ≤ R t) ∧ Monotone (fun t => R (max t b)) ∧
    ConvexOn ℝ Set.univ (fun t => R (max t b)) ∧
    ∀ t, t ≠ a → t ≠ b → cubicAt (expPot s) a b t < expPot s t

def meanBelow (X : Points n) (k : ℕ) (t : ℝ) : Prop :=
  ∀ A : Finset (Fin n × Fin n), A.card = k → (∀ e ∈ A, e.1 < e.2) →
    (∑ e ∈ A, dGram X e.1 e.2) < (k : ℝ)*t
def inCap (X : Points n) (r : ℕ) (h : ℝ) : Prop :=
  ∃ (e : E) (I : Finset (Fin n)), ‖e‖ = 1 ∧ I.card = r ∧ ∀ i ∈ I, h ≤ ⟪X i,e⟫
def profileOK (X : Points n) : Prop :=
  let means := if n = 7 then (![0.635,0.570,0.550,0.475,0.420,0.375,0.340,0.305,0.280,0.280,0.280,0.280] : Fin 12 → ℝ)
    else ![0.605,0.525,0.480,0.445,0.415,0.395,0.395,0.360,0.360,0.340,0.340,0.340]
  let caps := if n = 7 then (![0.765,0.680,0.650,0.630,0.630] : Fin 5 → ℝ)
    else ![0.790,0.720,0.685,0.670,0.655]
  (∀ i : Fin 12, meanBelow X (i.val+1) (means i)) ∧
    (∀ i : Fin 5, ¬inCap X (i.val+3) (caps i))

-- TASK M408 | 球冠强制第三移位幂增加 | 5.4，命题 5.2 的球冠估计 | M121,M122 | 普通 | 用无迹三阶矩分解移位三次和，将三项写成平方范数的正组合。球冠内取高度不低于下限的指定标号，对单变量非负三次式逐点求和，冠外只用非负性。对轴向三阶、二阶和一阶矩收缩施行加权 Cauchy 不等式，保留右边正部。允许重复点及闭球冠边界，轴必须为单位向量。
def M408 : Prop :=
  ∀ n (X : Points n) r h c, UnitPoints X → inCap X r h → -1 ≤ c → c ≤ h → h ≤ 1 →
    let α := 2*c-1
    let β := 2*c-c^2
    let C := (r : ℝ)*(1+h)*(h-c)^2+n*α/3-n*c^2
    (n : ℝ)*(n-1 : ℝ)/2-7*(n : ℝ)/2+(n : ℝ)^2/2+
      (max C 0)^2/(4/5+4*α^2/9+5*(3/5-β)^2/9) ≤ shiftSum X 3

def winsPowers (X Y : Points n) : Prop :=
  (∀ k : ℕ, shiftSum Y k ≤ shiftSum X k) ∧ ∃ k : ℕ, 0 < k ∧ shiftSum Y k < shiftSum X k

-- TASK M409 | 排序与球冠两表的逐次比较 | 5.4，命题 5.2 | M405,M407,M408,M121,M122 | 大数值 | 任一表项被违反时，按 cert/exclude/profile.py 取同一参照和各阶插值节点。先用球冠的向量和换得一组边的均值，再用凸余项及低阶矩核对有限阶。排序表最迟到十二次，球冠表到十九次；终止阶必须同时证明严格优势和底数优势，随后逐阶延伸。所有标号都计入，重复点不删，空格由均值单调性补齐。
def M409 : Prop :=
  (∀ X : Points 7, UnitPoints X → ¬profileOK X → winsPowers X ring7) ∧
  (∀ X : Points 8, UnitPoints X → ¬profileOK X → winsPowers X qEight)

-- TASK M410 | 两表的严格阈值及闭域分离 | 5.4，命题 5.2 | M401,M402,M405,M409 | 普通 | 用实际点对的任意定长子集表述最大若干项的均值，避免相同内积并列时的任意排序。逐次数的比较对互异点正谱用共同竞争者判据。允许重合时把移位级数延至一并直接求和，因为第一项起系数全正，严格一阶保留。参照本身互异可合法代入两种极小性，此证明不依赖预先排除碰撞。
def M410 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ X : Points n,
    (Realizable X → profileOK X) ∧
    (∀ f, positiveShift f (Set.Icc (-1) 1) → UnitPoints X →
      (∀ Y : Points n, UnitPoints Y → Energy (dot f) X ≤ Energy (dot f) Y) → profileOK X ∧ Configuration X)

-- TASK M411 | 满秩、凸包与共大圆点数 | 5.4，推论 5.3 | M410,M126,M202,M201 | 普通 | 若某单位方向的投影平方和太小，则向其垂直平面投影并按极角排序。八点使用最短间隙，七点先排除小间隙再估计七条边的均值，六点共大圆同理。最后假设全部在闭半球，沿内法线的负切向投影使各内积不增且有严格下降，由驻定性矛盾。分离超平面给凸包内点，全程保留严格常数。
def M411 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ X : Points n, Realizable X → FullRank X ∧
    (0 : E) ∈ interior (convexHull ℝ (Set.range X)) ∧
    MaxLt X (if n = 7 then 0.635 else 0.605) ∧
    ∀ e : E, ‖e‖ = 1 →
      (if n = 7 then (1 : ℝ)/50 else 1/15) < ∑ i, ⟪X i,e⟫^2 ∧
      (n = 8 → {i | ⟪X i,e⟫ = 0}.ncard ≤ 5)

def frontLimit : Fin 3 → ℝ := ![0.530,0.485,0.465]
def frontData : Fin 3 → Fin 14 → ℝ :=
  ![![1225,1436,-404,-2212,-2630,-1322,1567,5710,10771,16415,22384,28465,34492,40340],
    ![400,120,-900,-960,650,4000,9000,14800,21000,27400,33600,39500,45000,49900],
    ![180,-20,230,2050,5700,11100,18100,25500,32900,40100,46800,52800,58200,62800]]
def missesFront (X : Points 8) (k : Fin 3) := ¬meanBelow X (k.val+1) (frontLimit k)

-- TASK M412 | 最大边的相邻边与有限阶下界 | 5.4.1、5.4.2，式 (5.6) 至 (5.9) | M408,M405,M121,M122 | 大数值 | 先选定违反阈值的边组，再按真正的最大边及其十二条邻边建立中点和弦方向的估计，余十五条边保留非负余项。用矩平方控制方向误差，三次项用球冠估计。逐项核对 cert/mirror/means/check.py 及 extra.py 的有理多项式，在规定闭区间或正方形上证明三至十六阶表值，负下界不能改成零。
def M412 : Prop :=
  ∀ X : Points 8, Configuration X → ∀ k, missesFront X k → ∀ j : Fin 14,
    let p := j.val+3
    frontData k j / 100000 ≤ (shiftSum X p - shiftSum qEight p)/(1.53 : ℝ)^p

-- TASK M413 | 有符号阶数表在正半轴上的合并 | 5.4.2，十三次多项式 | - | 普通 | 三列分别把带负项的有限和除以公共三次幂，令自变量等于单位区间参数与其余量的比值，清除正分母。把所得十三次式按 Bernstein 基展开，按 cert/mirror/means/check.py 与 extra.py 的分数递推核对全部子区间控制系数。变换右端对应无穷远，原点需要按常数项单独保留。
def M413 : Prop :=
  ∀ k x, (0 : ℝ) ≤ x → 0 ≤ ∑ i : Fin 14, frontData k i * x^i.val /
    (((i.val+3).factorial : ℕ) : ℝ)

-- TASK M414 | 八点前三均值违反时的严格高阶优势 | 5.4.1，十七次起 | M405 | 普通 | 对违反均值的那一组实际边应用凸性，取移位底数的均值作幂下界。用参照四个内积的重数表对三列分别核对十七次严格比较。参照中每个底数严格小于所选阈值的移位值，因而除以阈值幂后逐项递减。无需在高阶再比较相邻边或使用方向误差，且严格号覆盖十七次起的所有整数。
def M414 : Prop :=
  ∀ X : Points 8, Configuration X → ∀ k, missesFront X k →
    ∀ p : ℕ, 17 ≤ p → shiftSum qEight p < shiftSum X p

-- TASK M415 | 八点最大三个内积的严格均值界 | 5.4，定理 5.4 | M412,M413,M414,M201,M122,M405 | 普通 | 将正指数移位展开并在同一构型上分成三个范围。一次及二次由设计下界，中段取相同的缩放自变量代入十三次式，高阶逐项非负且有严格项。对任一正指数都由同一个八点参照严格改进，积分后得到正谱限制。最后对每组边应用反证，实际边可有相等内积，不以去重后的内积值求均值。
def M415 : Prop :=
  (∀ X : Points 8, Configuration X → (∃ k, missesFront X k) → ∀ s, 0 < s →
    Energy (dot (expPot s)) qEight < Energy (dot (expPot s)) X) ∧
  ∀ X : Points 8, Realizable X → MaxLt X 0.530 ∧ meanBelow X 2 0.485 ∧ meanBelow X 3 0.465

def fourthRaw (h : ℝ) := 140*h^4-240*h^3+168*h^2-48*h+8
def fourthShift (h : ℝ) := fourthRaw h + 288*(h-1/3)^2
def fourthSlope (h : ℝ) := 560*h^3-720*h^2+912*h-240
def hStar (X : Points 8) := 1/3-Real.sqrt ((‖∑ i, X i‖^2+frameError X)/96)
def sharedH (X : Points 8) (l : ℝ) := max l (hStar X)
def frameH (X : Points 8) := max sqMin (1/3-Real.sqrt (frameError X)/Real.sqrt 96)
def traceFree3Sq (X : Points 8) := cubeNorm X - 3*‖∑ i, X i‖^2/5

-- TASK M416 | 正方反棱柱的矩与四次最佳高度 | 5.5.1，式 (5.10) | M405 | 普通 | 双层各自消去水平奇次矩，竖直方向利用相反高度与相同水平二阶矩，求出框架偏差和三阶张量。分别按四组内积计算原四次幂和与移位四次幂和，注意后者还有与高度无关的常数。验证导数表达式和严格递增性，以两端有理数夹住唯一根。高次幂和的高度凸性直接来自非负仿射底数。
def M416 : Prop :=
  (∃! h : ℝ, fourthSlope h = 0) ∧
  (∀ h, fourthSlope h = 0 → 0.325 < h ∧ h < 0.326) ∧ StrictMono fourthSlope ∧
  ∀ h, sqMin ≤ h → h ≤ 1/3 →
    Centered (antiprism h) ∧ thirdZero (antiprism h) ∧
    frameError (antiprism h) = 96*(1/3-h)^2 ∧ moment (antiprism h) 4 = fourthRaw h ∧
    shiftSum (antiprism h) 4 = 36+fourthShift h

def quadEnergy (X : Points 8) (A : Form3) := ∑ i, ⟪X i,qact A (X i)⟫^2
def affineForm8 (X : Points 8) (A : Form3) :=
  tracelessSym A ∧ (∑ i, ∑ j, (A i j)^2) = 1 ∧
  ∃ (b : E) (c : ℝ), ∀ i, ⟪X i,qact A (X i)⟫ = c + ⟪X i,b⟫
def lambdaLow (X : Points 8) :=
  8/3 - Real.sqrt (2/3)*Real.sqrt (frameError X) - ‖∑ i, X i‖^2/8
def mixedBound (X : Points 8) :=
  Real.sqrt (3/5)*Real.sqrt (traceFree3Sq X) +
    (2/5*Real.sqrt (2/3)+Real.sqrt (frameError X)/8)*‖∑ i, X i‖

-- TASK M417 | 二次型取值列的一阶投影估计 | 5.5.2，式 (5.12) | M304,M121 | 普通 | 由无迹二阶矩谱范数界估计中心化框架矩阵的最小特征值，正下界保证仿射满维。取一个非零无迹二次型使取值列为仿射列，按矩阵范数归一化。分离常数列与一次坐标列，使用三阶矩的无迹分解和对称张量收缩界控制后者；常数列保留八分之一系数。仅在下界严格为正时除以它。
def M417 : Prop :=
  ∀ X : Points 8, Configuration X → 0 < lambdaLow X →
    ∃ A, affineForm8 X A ∧ quadEnergy X A ≤ frameError X/8+(mixedBound X)^2/lambdaLow X

def frameContraction (X : Points 8) (A : Form3) :=
  (∑ i, ‖qact A (X i)‖^2)-8/3

-- TASK M418 | 四阶无迹张量和二次型检验 | 5.5.2，式 (5.13)、(5.14) | M121 | 普通 | 对称四阶张量用迹分成无迹部分、二阶无迹部分和标量部分，逐个计算各项相互正交和范数，得到普遍下界。再投影归一化二次型的对称平方，利用三维无迹矩阵的四次迹恒等式求投影范数。对两个无迹张量使用 Cauchy 不等式得到额外平方项。保留原始收缩量以供等号分类使用。
def M418 : Prop :=
  ∀ X : Points 8, Configuration X →
    12/5 + 3*frameError X/7 ≤ moment X 4 ∧ ∀ A, affineForm8 X A →
    12/5 + 3*frameError X/7 + 35/36*(16/15+4/7*frameContraction X A-quadEnergy X A)^2 ≤ moment X 4

def frameA (g : ℝ) := 16/15 - 4*g/(7*Real.sqrt 6) - g^2/8
def frameW (g : ℝ) := 12/5+3*g^2/7+35/36*(frameA g)^2

-- TASK M419 | 低阶矩控制四次幂和的损失 | 5.5.2，式 (5.15) | M417,M418 | 普通 | 对无迹对称单位矩阵的平方减去三分之一单位阵，计算其范数为根号六的倒数，得到框架收缩的精确下界。与取值列估计相减后只知道括号的单侧界，若该下界为负不能直接平方。先取正部，再用平方的切线下界，得到保留一次矩与无迹三阶矩不同系数的统一估计。不能将二者预先合并。
def M419 : Prop :=
  ∀ X : Points 8, Configuration X → 0 < lambdaLow X →
    let g := Real.sqrt (frameError X)
    0 < frameA g → frameW g - moment X 4 ≤ 35*frameA g/(18*lambdaLow X)*(mixedBound X)^2

-- TASK M420 | 四阶损失的全域估计 | 5.5.3，式 (5.16)、(5.17) | M418,M419 | 普通 | 按二阶偏差是否超过反棱柱允许的最大偏差，以及一阶和无迹三阶范数平方和是否达到三分之四分域。大偏差使用普遍下界；小偏差用正特征值下界和加权平方估计。核对边界的两个不等式方向，较精细的一项保留小于一的系数以追踪后续严格等号。较粗估计另供 Newton 基比较。
def M420 : Prop :=
  ∀ X : Points 8, Configuration X →
    let g := Real.sqrt (frameError X)
    let b := Real.sqrt 96*(1/3-sqMin)
    let s := ‖∑ i, X i‖^2
    let r := traceFree3Sq X
    frameW (min g b)-moment X 4 ≤ 0.9*(s+r)+0.1*max 0 (g^2-b^2) ∧
    (g ≤ b → s+r < 4/3 → frameW g-moment X 4 ≤ 0.996*(2*r+s/5))

-- TASK M421 | 四次比较取等时恢复两层 | 5.5.3、5.5.4 | M416,M417,M418,M420,M326,M333,M122 | 普通 | 从最低可选高度出发，把前三阶对第四移位幂的贡献和四阶损失比较。等号强制质心及三阶矩为零。若框架各向同性用三设计分类，否则追踪两次收缩取等，证明所选无迹二次型只有两种特征值，单特征方向给定所有点的绝对高度。应用一般两层判别，暂不固定相对转角。
def M421 : Prop :=
  ∀ X : Points 8, Configuration X →
    let h := sharedH X sqMin
    shiftSum (antiprism h) 4 ≤ shiftSum X 4 ∧
      (shiftSum (antiprism h) 4 = shiftSum X 4 →
        ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧ shape X = shape (squarePair h θ))

-- TASK M422 | 两层正方形的扭角代价 | 5.5.4 | - | 普通 | 保持两层高度不变，只计算十六条跨层边与交错情形的差。四个等距方位角的余弦一、三次幂和为零，二次和恒为二，四次和由四倍角给出。每种方位差各有四条边，故原四次与移位四次具有同一代价。公式在零高和极点也成立；只有非退化高度才从平方因子消失反推扭角。
def M422 : Prop :=
  ∀ h θ : ℝ, 0 ≤ h → h ≤ 1 →
    moment (squarePair h θ) 4 - moment (antiprism h) 4 = 4*(1-h)^4*Real.cos (2*θ)^2 ∧
    shiftSum (squarePair h θ) 4 - shiftSum (antiprism h) 4 = 4*(1-h)^4*Real.cos (2*θ)^2

-- TASK M423 | 前四个移位幂的共同参照 | 5.5，定理 5.5 | M405,M416,M421,M422,M121,M122 | 普通 | 先在下限等于最优编码高度时使用第四次不等式，按扭角代价确定等号。提高下限若改变实际高度，参照的移位四次和在允许区间严格下降，原等号不能保留。对一至三次直接计算质心和框架偏差提供的余量。四次比较使用同一实际高度，给出充分和必要两方向，兼容后续谱比较。
def M423 : Prop :=
  ∀ (X : Points 8) (l h₀ : ℝ), Configuration X → fourthSlope h₀ = 0 → sqMin ≤ l → l ≤ h₀ →
    let Y := antiprism (sharedH X l)
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → shiftSum Y k ≤ shiftSum X k) ∧
    (shiftSum Y 4 = shiftSum X 4 ↔ shape X = shape Y)

-- TASK M424 | 四次多项式势的唯一极小者 | 5.5.5，推论 5.6 | M416,M423 | 普通 | 将共同参照的高度下限取为移位四次和的极小参数，其余三项用非负系数相加，四次系数严格正保证取等时必须全等。把反棱柱族能量对平方高度求导，由严格凸性及两端导数符号给唯一根。二、三次系数同时为零时根就在左端。题面保留任意常数项，不额外要求势是正谱。
def M424 : Prop :=
  ∀ a b c d e h₀ : ℝ, 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 < e → fourthSlope h₀ = 0 →
    let eqn := fun h => e*fourthSlope h + 96*(c+3*d)*(h-1/3) = 0
    ∃ h ∈ Set.Ico h₀ (1/3), eqn h ∧
      (∀ r ∈ Set.Ico h₀ (1/3), eqn r → r = h) ∧
      UniqueMin (fun t => a+b*(1+t)+c*(1+t)^2+d*(1+t)^3+e*(1+t)^4) (antiprism h)

def newtonFour (h : ℝ) (j : ℕ) (t : ℝ) :=
  (t+h+(1-h)/Real.sqrt 2)^(min j 2)*(t-(2*h-1))^(j-2)

-- TASK M425 | 四个重节点 Newton 基函数的比较 | 5.5.5，推论 5.7 | M420,M421,M422,M416,M122 | 普通 | 另选只依赖二阶矩偏差的高度，按两个负内积各重复两次构造四个基函数。前三项展开为原幂非负组合，第四项代入四阶损失界，分离质心、无迹三阶及二阶超额三项，证明剩余系数全正。追踪等号令偏差消失后恢复两层和扭角。不可把这里的高度替换成含质心偏差的共同高度。
def M425 : Prop :=
  ∀ X : Points 8, Configuration X →
    let h := frameH X
    let E₀ := fun j => dot (newtonFour h j)
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 → Energy (E₀ j) (antiprism h) ≤ Energy (E₀ j) X) ∧
    (Energy (E₀ 4) (antiprism h) = Energy (E₀ 4) X ↔ shape X = shape (antiprism h))

def badFixed8 (X : Points 8) (u : E) :=
  Mirror X u ∧
  (((fixed X u).ncard = 4 ∧ ¬∃ v, Perpendicular X u v ∧ fixed X v = Set.range X \ fixed X u) ∨
  ((fixed X u).ncard = 2 ∧ ¬∃ v, Perpendicular X u v ∧ (fixed X v).ncard = 2 ∧
    Disjoint (fixed X u) (fixed X v)))

-- TASK M426 | 两种八点镜面共用的比较构型 | 5.7，引理 5.8 | M348,M402,M405,M416,M423 | 普通 | 对平方高度严格大于最优编码高度的正方反棱柱，四种内积给出两个互不相交的最大边四圈。由共同反射轴分类，任何有固定点的镜面都恰有两点且另有垂直镜面，排除两种反证假设下的全等。前四次用共同参照并在第四次取得严格差，再将同一高度的全部高次不等式接入共同竞争者判据。
def M426 : Prop :=
  ∀ (X : Points 8) u, Configuration X → badFixed8 X u →
    (∀ h, sqMin < h → h < 1 → shape X ≠ shape (antiprism h)) ∧
    ∀ l, sqMin < l → l ≤ 0.325 →
      (∀ k : ℕ, 5 ≤ k → shiftSum (antiprism (sharedH X l)) k ≤ shiftSum X k) → ¬Realizable X

def normalizedJ (k : ℕ) := (3/4 : ℝ)^k * shiftSum qEight k

-- TASK M427 | 间隙分配与次数延伸 | 5.6，式 (5.18) | M405 | 普通 | 归一化使参照的底数均不超过一，故其幂和非增。把各间隙所得余项下界加上共同斜率乘间隙偏差，利用总角度消去线性项；已单独计算的固定边不再分配。次数延伸对每一条实际边用幂函数在一处的切线后求和，允许零底数和起始次数，以实际边数而非重复分配次数计量。
def M427 : Prop :=
  Antitone normalizedJ ∧
  (∀ (m : ℕ) (p k : ℕ) (z : Fin m → ℝ), 0 < p → p ≤ k → (∀ i, 0 ≤ z i) →
    (m : ℝ)+(k : ℝ)/p*((∑ i, z i^p)-m) ≤ ∑ i, z i^k) ∧
  ∀ (m : ℕ) (x y : Fin m → ℝ) (s D d : ℝ), 0 < m → (∑ i, x i) = 2 →
    (∀ i, (D-d)/m < y i + s*(x i-2/(m : ℝ))) → D < d + ∑ i, y i

-- TASK M428 | 移动参照高度的截断 | 5.8，式 (5a)、(6) | M405 | 普通 | 对几何盒内同一点先固定高度上界及下限，再取截断和修正高度。修正值若低于原值，则两者都在零点三二五至三分之一内。用四组移位底数的显式导数，先在五次核对严格正号，再由最大底数优势逐次延伸。实际比较只允许向这一个修正高度转移，不能为每个次数另选高度。
def M428 : Prop :=
  ∀ (X : Points 8) (d L : ℝ), 0.265 ≤ d → d ≤ 0.325 → hStar X ≤ L →
    let v := max d (min (1/3) L)
    let w := sharedH X (min 0.325 v)
    w ≤ v ∧ ∀ k : ℕ, 5 ≤ k → shiftSum (antiprism w) k ≤ shiftSum (antiprism v) k

-- TASK M429 | 镜面对称的五分量仿射上界 | 5.8，式 (5) | - | 普通 | 对第三坐标为法向的镜像构型分别计算两个水平质心分量、水平无迹二阶矩的两个分量与法向偏差。法向奇项相消，用迹恒等式把框架平方范数改写为五个归一化分量的平方和。用任一长度不超过一的向量作内积，逐项扣除仿射近似的绝对误差，得到同一点所需的高度上界。
def M429 : Prop :=
  ∀ (X : Points 8), Configuration X → Mirror X (xyz 0 0 1) →
    let z : Fin 5 → ℝ := ![(∑ i, X i 0)/(2*Real.sqrt 24), (∑ i, X i 1)/(2*Real.sqrt 24),
      (8/3-∑ i, X i 2 ^ 2)/8, (∑ i, (X i 0 ^ 2-X i 1 ^ 2))/(2*Real.sqrt 48),
      (∑ i, X i 0 * X i 1)/Real.sqrt 48]
    ∀ m ε η : Fin 5 → ℝ, (∀ i, |z i-m i| ≤ ε i) → (∑ i, η i ^ 2) ≤ 1 →
      hStar X ≤ 1/3-(∑ i, η i*m i)+∑ i, |η i| *ε i

-- TASK M430 | 同一次数区间的加权幂和下界 | 5.8，式 (7) 至 (9) | - | 普通 | 固定下端次数及任意较大整数次数，用二者的比值在一处作幂函数切线。逐边先截取正部再施 Hölder 不等式，精确保留非负权的共轭范数。把权归一并令加权平均至少为一即可消去次数比，所得下界对全部后续次数有效。按实际边计数，允许零权和零底数，无穷尾部仍逐个有限整数处理。
def M430 : Prop :=
  ∀ (m a k : ℕ) (z w : Fin m → ℝ), 1 < a → a ≤ k → (∀ i, 0 ≤ z i ∧ 0 ≤ w i) →
    let r := (a : ℝ)/k
    let p := (a : ℝ)/((a : ℝ)-1)
    let B := (∑ i, (w i)^p)^(1/p)
    (∑ i, w i*(z i-1+r)) ≤ r*B*(∑ i, z i^k)^((1 : ℝ)/a) ∧
    ((∑ i, w i) = 1 → 1 ≤ (∑ i, w i*z i) → 1 ≤ B^a * (∑ i, z i^k))

def supportPower (a : ℕ) (S β v r : ℝ) : ℝ :=
  if r = 0 then S*v else
    let p := (a : ℝ)/r
    let R := squareEnergy (fun t => ((1+t)/(1+v))^p) v
    S*(v-r*(1+v))+β*r*(1+v)*R^((1 : ℝ)/a)

-- TASK M431 | 高度和次数倒数的两次凸性 | 5.8，式 (9)、(10) | M405 | 普通 | 先在固定次数比下将参照幂和根写成仿射底数的范数，再固定高度用指数函数的透视变换与非负分量范数处理次数倒数。零端点用归一化幂和至多二十八的界取连续延拓。逐次使用两种凸性可用同一高度斜率及两个截距给出仿射上界，次数区间或高度区间缩为单点也不必除以宽度。
def M431 : Prop :=
  ∀ (a : ℕ) (S β : ℝ), 1 < a → 0 ≤ β →
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Icc 0.265 (1/3)) (fun v => supportPower a S β v r)) ∧
    ∀ v ∈ Set.Icc (0.265 : ℝ) (1/3), ConvexOn ℝ (Set.Icc 0 1) (supportPower a S β v)

def angleDot (s t v w u : ℝ) :=
  t*Real.cos v*Real.cos w*Real.cos u + s*Real.sin v*Real.sin w

-- TASK M432 | 三类角坐标的一阶余项 | 5.8，角度坐标的共同余项 | - | 普通 | 在线段上求内积的二、三阶导数，按半宽和控制绝对值，再将中心混合二次项保留共同的三个符号。逐个变量取端点，合并同时反号的顶点得到两种最大值，和通用二次界取小。令第二纬度及增量为零得到双角式，再令第一纬度也为零可单独收紧单角式。对应 cert/mirror/angular.hpp，半宽可为零。
def M432 : Prop :=
  ∀ s t v w u x y z R S W : ℝ, Sign s → Sign t → |x| ≤ R → |y| ≤ S → |z| ≤ W →
    let f := fun h => angleDot s t (v+h*x) (w+h*y) (u+h*z)
    let D := R+S+W
    let a := -(t*Real.sin v*Real.sin w*Real.cos u+s*Real.cos v*Real.cos w)*R*S
    let b := -t*Real.sin v*Real.cos w*Real.sin u*R*W
    let c := -t*Real.cos v*Real.sin w*Real.sin u*S*W
    let L := (R^2+S^2)*max 0 (f 0)/2 + W^2*max 0 (t*Real.cos v*Real.cos w*Real.cos u)/2 +
      max (a+|b+c|) (-a+|b-c|) + D^3/6
    f 0 + deriv f 0 - min (D^2/2) L ≤ f 1

def fiveCircle (X : Points 7) :=
  ∃ e : E, ‖e‖ = 1 ∧ 5 ≤ {i | ⟪X i,e⟫ = 0}.ncard

-- TASK M433 | 正五边形插值的 Fourier 系数 | 6.1，定理 6.1 | M407 | 普通 | 在正五边形的两种内积处做指数势的三次 Hermite 插值。把所得多项式代入余弦后按三倍角展开，第一项用指数均值的凸性，第三项由双曲函数的导数得到正号。第二项的积分密度会变号，要在变号点比较指数权后才可证明关于指数的严格凸性。注意常数项不受符号限制。
def M433 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ c a b d : ℝ, s/2 ≤ a ∧ s^2/8 ≤ b ∧ 0 < d ∧
    ∀ θ : ℝ, cubicAt (expPot s) ((-1-Real.sqrt 5)/4) ((-1+Real.sqrt 5)/4) (Real.cos θ) =
      c+2*(a*Real.cos θ+b*Real.cos (2*θ)+d*Real.cos (3*θ))

-- TASK M434 | 五点共大圆时的唯一最低全等类 | 6.1，定理 6.1 | M433,M407,M201 | 普通 | 任选五个共大圆点，先把其余两点的中点投影到圆平面，以凸性比较它们到每个圆上点的贡献。圆内由插值和 Fourier 系数控制一、二阶复幂和，对这两项配方，利用指数余项的严格下界迫使投影为零。追踪严格凸性及接触内积恢复两极和正五边形，再对非零正谱积分。
def M434 : Prop :=
  Configuration bipyramid ∧ HasType bipyramid D5h [2,5] ∧
    ∀ X : Points 7, Configuration X → fiveCircle X → ∀ f, Spectrum f →
      Energy (dot f) bipyramid ≤ Energy (dot f) X ∧
      (Energy (dot f) bipyramid = Energy (dot f) X ↔ shape X = shape bipyramid)

def remSum8 (k : ℕ) (a b : ℝ) := Energy (dot (remPower k (3/4) a b)) qEight
def gapBase (q r x : ℝ) := Real.sqrt ((1-q)*(1-r))*Real.cos (Real.pi*x)
def antiSlope : Fin 16 → ℝ :=
  ![109,356,749,1292,1985,2823,3799,4903,6127,7459,8891,10413,12017,13695,15439,17243]

-- TASK M435 | 对跖构型的有限阶间隙比较 | 6.2，式 (6.1) | M407 | 大数值 | 采用固定的两个插值节点，在每个间隙中分配两端高度对两极的余项各半份，邻边用异号高度下界及右截断余项。对四至十九次逐项核对 cert/exclude/antipode.cpp 中的斜率。间隙不小于半周直接用线性项，其余在三维闭立方体上用高度平方凸切线和余弦界，保留两极间已单计的固定边。
def M435 : Prop :=
  ∀ (j : Fin 16) (q r x : ℝ), q ∈ Set.Icc 0 1 → r ∈ Set.Icc 0 1 → 0 ≤ x →
    let k := j.val+4
    let R := remPower k (3/4) (-39/50) (13/50)
    let B := fun t => R (Real.sqrt t)+R (-Real.sqrt t)
    (remSum8 k (-39/50) (13/50) - R (-1))/6 <
      (B q+B r)/2+R (max (13/50) (gapBase q r x-Real.sqrt (q*r)))+antiSlope j/1000*(x-1/3)

-- TASK M436 | 对跖构型二十次的支撑不等式 | 6.2，式 (6.2) | - | 大数值 | 将两个端点的纬度绝对值平均后取正弦，用凸性同时控制相邻边和至较近极点的边。在三分之一处函数及梯度都为零，先按 cert/exclude/antipode.cpp 对中心小方形证明 Hessian 正定，再对其余闭矩形逐域给直接或一阶下界。角间隙超过半周时线性项单独足够，故总式是非严格比较。
def M436 : Prop :=
  ∀ a x : ℝ, a ∈ Set.Icc 0 (1/2) → 0 ≤ x →
    2 ≤ (3*(1+a)/4)^20 + (3*(1-a^2)*(1+Real.cos (Real.pi*x))/4)^20 +
      20*Real.pi/Real.sqrt 3*(x-1/3)

-- TASK M437 | 八点中排除对跖点对 | 6.2，定理 6.2 | M435,M436,M427,M405,M402,M121,M122 | 普通 | 以对跖点为两极，余六点按方位排序并允许零间隙。有限阶把六项比较相加，核验插值多项式三个非常数系数非负。高阶若有绝对高度至少二分之一则用单边优势，否则选六条邻边及六条到较近极点的边，二十次归一化和至少十二。用实际十二条边延伸尾部，配合三设计最低前三阶排除正谱极小性。
def M437 : Prop :=
  (∀ X : Points 8, Configuration X → hasOpposite X →
    ∀ k : ℕ, 4 ≤ k → shiftSum qEight k < shiftSum X k) ∧
  ∀ X : Points 8, Realizable X → ¬hasOpposite X

def cubicPositive (k : ℕ) (a b : ℝ) : Prop :=
  ∃ c d e f : ℝ, 0 < d ∧ 0 < e ∧ 0 < f ∧
    ∀ t, cubicAt (fun x => (3*(1+x)/4)^k) a b t = c+d*t+e*t^2+f*t^3

-- TASK M438 | 无固定点镜面的有限阶支撑 | 6.3，式 (6.3) | M407 | 大数值 | 对每个四至二十三次幂，先选一对插值节点、共同斜率及最低高度平方，证明较小高度可由单边排除。余下两高度及间隙按 cert/exclude/mirror.cpp 做闭域检验。相邻两对之间有四条边，两种内积各计两次，内部两条边各分一半。利用平方因子的余项公式控制接触附近误差，并核对三个正系数。
def M438 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 23 → ∃ a b s q₀ : ℝ, -1 ≤ a ∧ a < b ∧ b < 1 ∧
    cubicPositive k a b ∧ 0 < s ∧ q₀ ∈ Set.Icc 0 1 ∧
    (0 < q₀ → normalizedJ k < (3*(1-q₀)/2)^k) ∧
    ∀ q r x, q ∈ Set.Icc q₀ 1 → r ∈ Set.Icc q₀ 1 → 0 ≤ x →
      let R := remPower k (3/4) a b
      remSum8 k a b/4 < (R (1-2*q)+R (1-2*r))/2 +
        2*R (gapBase q r x+Real.sqrt (q*r))+2*R (gapBase q r x-Real.sqrt (q*r))+s*(x-1/2)

-- TASK M439 | 无固定点镜面的二十四次支撑 | 6.3，式 (6.4) | - | 大数值 | 二十四次起只保留每对内部边及相邻同侧边。按 cert/exclude/mirror.cpp 先在两个高度平方均为三分之一、间隙为半个单位的中心核对值与梯度消失，利用中心邻域上的正定 Hessian 处理等号。其余区间用向外取整证明统一下界，超过半周的间隙由线性项直接处理。下限零点二六本身包含在闭域。
def M439 : Prop :=
  ∀ q r x : ℝ, q ∈ Set.Icc 0.26 1 → r ∈ Set.Icc 0.26 1 → 0 ≤ x →
    3 ≤ ((3*(1-q)/2)^24+(3*(1-r)/2)^24)/2 +
      2*(3*(1+gapBase q r x+Real.sqrt (q*r))/4)^24+24*Real.pi*(x-1/2)

-- TASK M440 | 八点镜面固定点数 | 6.3，定理 6.3 | M438,M439,M427,M437,M411,M402,M405 | 普通 | 投影为零时先用对跖分支，否则将四个镜像点对按方位循环排序。二十三次以前逐间隙分配余项；二十四次起若有较低点对则单边足够，否则四条内部边和八条相邻同侧边的归一化和至少十二。用次数延伸判据得到全部高阶比较。镜像置换的奇偶性以及大圆点数限制再排除六或八个固定点。
def M440 : Prop :=
  (∀ (X : Points 8) u, Configuration X → Mirror X u → (fixed X u).ncard = 0 →
    ∀ k : ℕ, 4 ≤ k → shiftSum qEight k < shiftSum X k) ∧
  ∀ (X : Points 8) u, Realizable X → Mirror X u → (fixed X u).ncard = 2 ∨ (fixed X u).ncard = 4

def rotOrder (X : Points n) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ Q : O, Preserves (fun i => Q (X i)) (turn (2*Real.pi/k) 1 1)
def hasHigh (X : Points n) := ∃ k, 3 ≤ k ∧ rotOrder X k
def doubleSquares (z w θ : ℝ) : Points 8 := fun i =>
  if i.val < 4 then polar z (i.val*(Real.pi/2))
  else polar w (((i.val : ℝ)-4)*(Real.pi/2)+θ)

-- TASK M441 | 旋转轨道的计数及阶数上限 | 6.4，旋转轨道 | M410 | 普通 | 以旋转轴作第三轴，轴外每个点的轨道是同一纬圈上的完整正多边形，轴上最多容纳两极。先把标号数写为轨道长度的倍数加至多二，再由相邻边余弦算出六阶以上至少六条边达到二分之一。与排序表第六项严格界冲突。该论证只排除高阶旋转，不对反向元素的阶数作假设。
def M441 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ (X : Points n) k, Realizable X → rotOrder X k →
    k ≤ 5 ∧ ∃ a b : ℕ, 0 < a ∧ b ≤ 2 ∧ n = a*k+b

-- TASK M442 | 七点五阶旋转的双锥 | 6.4，五阶旋转 | M441,M434,M202,M201 | 普通 | 轨道计数迫使七点含两极和一个正五边形环。将纬度降到零时，每对不同环点的内积随高度平方严格下降，到两极的能量之和由凸性也不增加。因正谱严格递增，非零高度不可能达到全局最低。赤道五边形由两极和五点大圆结论确定完整点群。须给出实际全等及轨道类型两个结论。
def M442 : Prop :=
  ∀ X : Points 7, Realizable X → rotOrder X 5 →
    shape X = shape bipyramid ∧ HasType X D5h [2,5]

-- TASK M443 | 剩余高阶旋转的双环坐标 | 6.4、6.5，轨道分解 | M441,M437 | 普通 | 逐个检查三、四、五阶的余数，七点四阶及八点五阶要求三个极点，八点三阶需要对跖点对。七点三阶把唯一固定点置于北极，八点四阶取两个完整正方形轨道。首环相位归零，次环通过旋转标号与反射化到基本闭区间。两环均不包含极点，允许等高但实际点必须互异。零纬度轨道也应保留。
def M443 : Prop :=
  (∀ X : Points 7, Realizable X → hasHigh X → ¬rotOrder X 5 →
    rotOrder X 3 ∧ ∃ a b θ : ℝ, |a| < 1 ∧ |b| < 1 ∧ θ ∈ Set.Icc 0 (Real.pi/3) ∧
      shape X = shape (triangles7 a b θ)) ∧
  ∀ X : Points 8, Realizable X → hasHigh X →
    rotOrder X 4 ∧ ∃ a b θ : ℝ, |a| < 1 ∧ |b| < 1 ∧ θ ∈ Set.Icc 0 (Real.pi/4) ∧
      shape X = shape (doubleSquares a b θ)

def crossRing (k : ℕ) (a b θ : ℝ) (j : Fin k) :=
  a*b + Real.sqrt (1-a^2)*Real.sqrt (1-b^2)*Real.cos (θ+2*Real.pi*j.val/k)

-- TASK M444 | 两个正多边形环的最优相位 | 6.4，根的运动 | M406,M201,M202 | 普通 | 以相位乘阶数的余弦为自变量，跨环余弦是 Chebyshev 多项式减常数的根。在开区间求导时根互异，先对单个正指数用差商公式证明导数正，再积分到非零正谱。两端有重根，仅在实际内积小于一时取连续极限。另证交错时最大跨环内积也最小，便于同时施加最大内积限制。
def M444 : Prop :=
  ∀ (k : ℕ) (a b θ : ℝ) f, 2 ≤ k → |a| < 1 → |b| < 1 → 0 ≤ θ → θ < Real.pi/k →
    (∀ j, crossRing k a b θ j < 1) → Spectrum f →
    (∑ j, f (crossRing k a b (Real.pi/k) j)) < (∑ j, f (crossRing k a b θ j)) ∧
    ∀ i, ∃ j, crossRing k a b (Real.pi/k) i ≤ crossRing k a b θ j

-- TASK M445 | 两个正方形环的纬度对称化 | 6.4，命题 6.4 | M443,M444,M410,M202,M201 | 普通 | 把两个纬度角写成均值加减半差。半差绝对值不小于四分之一圆周角的一半时，同层八条相邻边均值过高。否则以相反的半差替换原纬度，环内能量按凸性不增，各跨环边逐项不增，非零均值导致严格改进。先确认相位交错以防替换产生碰撞。半差为零时保留平方高度零，下一步由导数排除。
def M445 : Prop :=
  ∀ X : Points 8, Realizable X → hasHigh X →
    ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧ shape X = shape (antiprism h)

-- TASK M446 | 正方反棱柱族内的唯一最佳高度 | 6.4，命题 6.4 | M405,M406,M201,M202 | 普通 | 四组内积关于平方高度均仿射，故能量在零至一的左闭右开区间严格凸。左侧编码高度处用导数函数的凸性和一个严格内积比较得负号。三分之一处的导数泛函消去二次以下多项式，三次项由四节点差商及四阶导数严格为正。零高仍是八个不同点，右端碰撞不代入，得到族内唯一极小值。
def M446 : Prop :=
  ∀ f, Spectrum f → ∃ h : ℝ, sqMin < h ∧ h < 1/3 ∧
    HasDerivAt (squareEnergy f) 0 h ∧
    ∀ u : ℝ, 0 ≤ u → u < 1 → u ≠ h → squareEnergy f h < squareEnergy f u

-- TASK M447 | 八点高阶旋转的完整分类 | 6.4，命题 6.4 | M445,M446,M405,M102 | 普通 | 将高阶旋转构型的全局最低性限制到全部反棱柱高度，按族内唯一性排除零高和两个区间端点。此时最大边严格限制在每层的四条相邻边，两个连通分支的质心给出不变轴。分别枚举保层的八个平面对称和交换层的另八个变换，核对正是审定旋转反射群及一个八点轨道。两层交换还保证轨道传递。
def M447 : Prop :=
  ∀ X : Points 8, Realizable X → hasHigh X → HasType X D4d [8] ∧
    ∃ h, sqMin < h ∧ h < 1/3 ∧ shape X = shape (antiprism h)

def ringBox (a b : ℝ) := a ∈ Set.Icc 0.21 0.31 ∧ b ∈ Set.Icc 0.58 0.69
def wideRingBox (a b : ℝ) := a ∈ Set.Ioo 0.08 0.36 ∧ b ∈ Set.Ioo 0.50 0.72
def firstRingRoot (x : ℝ) := 0.21013 < x ∧ x < 0.21014 ∧ 3*x^3-9*x^2-3*x+1 = 0
def ringStationary (f : ℝ → ℝ) (a b : ℝ) :=
  HasDerivAt (fun x => ringEnergy f x (-b)) 0 a ∧ HasDerivAt (fun y => ringEnergy f a (-y)) 0 b
def ringCurvature (f : ℝ → ℝ) (a b u v : ℝ) :=
  iteratedDeriv 2 (fun t => ringEnergy f (a+t*u) (-(b+t*v))) 0

-- TASK M448 | 七点两三角环的同侧和外围排除 | 6.5，初步范围 | M405,M121,M122 | 大数值 | 先将同侧环换到南侧得到共同能量下界，异侧则固定北半球高度为第一参数。按 cert/exclude/latitudes.py 在同侧方形和异侧四个外围矩形上用区间底数下界验证三至五十九次。六十次起只需三条达到阈值的实际边，另用底数比值延伸。闭边界都交给排除，内部保留严格开区间并允许交换两环。
def M448 : Prop :=
  ∀ a b : ℝ, |a| < 1 → |b| < 1 → ¬wideRingBox a (-b) → ¬wideRingBox b (-a) →
    winsPowers (triangles7 a b (Real.pi/3)) ring7

-- TASK M449 | 三角环驻点的高度矩形 | 6.5，左端与驻点方程 | M401 | 大数值 | 在初步矩形内分别对两高度求导，将六种边按共同方向系数组合。依据 cert/exclude/force.py 核对四个外围闭条带的整数方向，零阶由质心精确式验证，正次数逐项估计至某一正项同时取得数值与底数优势，从此尾部同号。只排除矩形以外和四条边界，不把附加网格的留存盒当作已实现构型。
def M449 : Prop :=
  ∀ f a b, Spectrum f → wideRingBox a b → ringStationary f a b →
    0.21 < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69

-- TASK M450 | 三角环高度的精确左端 | 6.5，左端与驻点方程 | M202,M201 | 普通 | 在初始小区间用三次式严格递减和端点异号确定唯一根。比较跨环最大内积与北环高度，按两种次序对导数函数使用凸组合，再将两个驻点方程的系数归并。cert/exclude/convexity.py 中的三个小区间给系数符号，须用闭端点复核。只由必要驻点条件推出严格左界，不能断言根本身为有限谱极小点。
def M450 : Prop :=
  (∃! x, firstRingRoot x) ∧
  ∀ f a b x, Spectrum f → ringBox a b → ringStationary f a b → firstRingRoot x → x < a

-- TASK M451 | 两个高度方向的逐次曲率 | 6.5，二阶导数 | - | 大数值 | 逐个内积计算对任意方向的二阶变分。一次项由质心平方给半正定，二至十四次按 cert/exclude/convexity.py 的七个闭盒验证二阶矩阵正定。十五次以上单独合并跨环最大内积和极点边，按两个底数的大小及差值分区，验明行列式始终正，其余各项半正定。结论限于 a 不小于 M450 指定根的闭矩形。
def M451 : Prop :=
  ∀ a b u v, ringBox a b → (∃ x, firstRingRoot x ∧ x ≤ a) → (u : ℝ) ≠ 0 ∨ v ≠ 0 →
    0 ≤ ringCurvature (fun t => 1+t) a b u v ∧ ∀ k : ℕ, 2 ≤ k →
      0 < ringCurvature (fun t => (1+t)^k) a b u v

-- TASK M452 | 三重旋转七点最低者与严格凸性 | 6.5，命题 6.5 | M443,M444,M448,M449,M450,M451,M402,M401,M442 | 普通 | 由旋转轨道选出北极和交错三角环，若另有五阶旋转则双锥完整群排除三阶。先用逐次能量比较定位，再以两高度驻点方程收紧到严格矩形。在 a 不小于指定代数根的闭矩形上对幂级数逐项求导，方向曲率为正推出严格凸性和固定势下的唯一性。按内积分布识别极点及两环，排除其他点群，结论只针对有三阶旋转的分支。
def M452 : Prop :=
  ∀ f, Spectrum f →
    (∀ a b u v, ringBox a b → (∃ x, firstRingRoot x ∧ x ≤ a) → (u : ℝ) ≠ 0 ∨ v ≠ 0 → 0 < ringCurvature f a b u v) ∧
    ∀ X : Points 7, Minimum (dot f) X → rotOrder X 3 →
      HasType X C3v [1,3,3] ∧
      (∃ a b x, firstRingRoot x ∧ x < a ∧ a < 0.31 ∧ 0.58 < b ∧ b < 0.69 ∧
        shape X = shape (triangles7 a (-b) (Real.pi/3))) ∧
      ∀ Y : Points 7, Minimum (dot f) Y → rotOrder Y 3 → shape Y = shape X

def improper4 : Set (E → E) :=
  {g | ∃ j : Fin 4, g = turn (j.val*(Real.pi/2)) 1 ((-1)^j.val)}
def exactImproper4 (X : Points 8) :=
  ∃ Q : O, FullGroup (fun i => Q (X i)) = improper4
def validS4 (f : ℝ → ℝ) :=
  ContDiffOn ℝ 4 f (Set.Iio 1) ∧ ∀ x ∈ Set.Ico (-1 : ℝ) 1,
    0 < iteratedDeriv 2 f x ∧ 0 < iteratedDeriv 3 f x ∧ 0 < iteratedDeriv 4 f x
def twoS4 (A B θ : ℝ) : Points 8 := fun i =>
  if i.val < 4 then polar (((-1 : ℝ)^i.val)*Real.sqrt A) (i.val*(Real.pi/2))
  else polar (((-1 : ℝ)^i.val)*Real.sqrt B) (((i.val : ℝ)-4)*(Real.pi/2)+θ)
def s4Cost (f : ℝ → ℝ) (A B θ : ℝ) := Energy (dot f) (twoS4 A B θ)
def s4Average (f : ℝ → ℝ) (x a : ℝ) :=
  if a = 0 then iteratedDeriv 2 f x else (deriv f (x+a)-deriv f (x-a))/(2*a)
def s4Param (A B a b : ℝ) :=
  0 < B ∧ B < A ∧ A < 1 ∧ 0 ≤ a ∧ 0 < b ∧ a^2+b^2 = (1-A)*(1-B)
def s4Equations (f : ℝ → ℝ) (A B a b : ℝ) : Prop :=
  let p := Real.sqrt (A*B)
  let Q := s4Average f (-p) b
  let g := deriv f
  let T := (g (p+a)+g (p-a)-g (-p+b)-g (-p-b))/2
  g (2*A-1)-g (-A)+(p/A)*T-(1-B)*Q = 0 ∧
  g (2*B-1)-g (-B)+(p/B)*T-(1-A)*Q = 0

-- TASK M453 | 四重旋转反射的两个轨道与驻点方程 | 6.6，式 (6.5) | M125 | 普通 | 枚举轴上长度二及轴外长度四的轨道，证明八点只能有两个四点轨道。若高度相等或相位沿轴，直接展示额外镜面；一轨道在赤道时借严格凸性比较对称两点均值。其余情形用平方高度和相位平方分量为变量，分别求角度和两个高度导数。势在负一左侧取光滑延拓，只在实际内积处取值。
def M453 : Prop :=
  ∀ f X, validS4 f → Configuration X → Stationary f X → exactImproper4 X →
    ∃ A B a b : ℝ, s4Param A B a b ∧ 0 < a ∧ s4Equations f A B a b ∧
      s4Average f (Real.sqrt (A*B)) a = s4Average f (-Real.sqrt (A*B)) b

def s4Difference (f : ℝ → ℝ) (A B a b : ℝ) :=
  let p := Real.sqrt (A*B)
  let g := deriv f
  p/(A-B)*(g (2*A-1)-g (-A)+g (-B)-g (2*B-1)) +
    (b-p-a)*s4Average f p a - (g (p-a)-g (-p-b))

-- TASK M454 | 消去最高跨轨道内积和较大高度 | 6.6，式 (6.6) | - | 普通 | 同时处理内部角度驻点及镜面对称端点的反证。由两区间上二阶导数的均值比较推出半宽差大于两倍中心距，再由高度方程推导严格高度范围。相减后配成最高内积项消失的线性组合，内部为零，端点非正。较大高度用长度一的子区间及 Jensen 不等式与跨轨道上界比较，直接排除。
def M454 : Prop :=
  ∀ f A B a b, validS4 f → s4Param A B a b → s4Equations f A B a b →
    s4Average f (Real.sqrt (A*B)) a ≤ s4Average f (-Real.sqrt (A*B)) b →
    (a = 0 ∨ s4Average f (Real.sqrt (A*B)) a = s4Average f (-Real.sqrt (A*B)) b) →
    1/3 < A ∧ A ≤ 23/25 ∧ B < (1-A)/(1+3*A) ∧ a+2*Real.sqrt (A*B) < b ∧
    s4Difference f A B a b ≤ 0

-- TASK M455 | 三原子与均匀测度的凸序比较 | 6.6，三点测度与均匀测度 | - | 普通 | 将极限角度的三个正区间各用重心代替，核对总质量相同，按第二高度的凹性在两端证明一次矩差严格正。截断一次函数的差在相邻原子之间为凹，只有落在负积分区间内的两个断点需要计算。分别按中心距与第一个原子绝对值、第二个原子与半宽的大小分支，清分母前核对严格正性。
def M455 : Prop :=
  ∀ A B : ℝ, 1/3 < A → A ≤ 23/25 → 0 < B → B < (1-A)/(1+3*A) →
    let p := Real.sqrt (A*B)
    let r := Real.sqrt ((1-A-B-A*B)/2)
    let u := (A-1)/2
    let v := (B-1)/2
    let α := (3*A-1)/(A-B)
    let β := (1-3*B)/(A-B)
    0 < α*u+β*v+p+4*r ∧
    ∀ z : ℝ, ((max 0 (2*p-r-z))^2-(max 0 (-r-2*p-z))^2)/(2*p) ≤
      α*max 0 (u-z)+β*max 0 (v-z)+max 0 (p-z)

-- TASK M456 | 由截断一次函数得到严格正差 | 6.6，角度归约 | M455 | 普通 | 固定两个高度，将第一半宽增至两区间端点接合。对线性函数微分证明差不增；对每个截断一次函数，阈值未超过积分右端时同理，超过后直接用负项消失。端点用三原子比较。最后将二阶导数写成常数、一次项与截断一次函数积分，负一处三阶导数为正提供严格性。半宽零按连续均值处理。
def M456 : Prop :=
  ∀ f A B a b, validS4 f → s4Param A B a b → 1/3 < A → A ≤ 23/25 →
    B < (1-A)/(1+3*A) → a+2*Real.sqrt (A*B) < b → 0 < s4Difference f A B a b

-- TASK M457 | 四重旋转反射排除与相对转角稳定 | 6.6，定理 6.6 | M453,M454,M456,M125 | 普通 | 若完整群只有四重旋转反射群，两个轨道给出内部角度的驻点方程，消元后的差同时非正和严格正。对相位直角且平方高度严格不等、均正的边界，按真实角度方程取第二个均值，反证它严格小于正中心处二阶导数，再对角度作二阶展开。原势只在负一至一的左闭右开区间规定，使用相同取值的光滑延拓。
def M457 : Prop :=
  ∀ f : ℝ → ℝ, (∃ g, validS4 g ∧ Set.EqOn f g (Set.Ico (-1) 1)) →
    (∀ X : Points 8, Configuration X → Stationary f X → ¬exactImproper4 X) ∧
    ∀ A B : ℝ, 0 < B → B < A → A < 1 → Stationary f (twoS4 A B (Real.pi/2)) →
      0 < iteratedDeriv 2 (s4Cost f A B) (Real.pi/2)

def containsD2 (X : Points 8) :=
  ∃ Q : O, D2 ⊆ FullGroup (fun i => Q (X i))
def twoParity (X : Points 8) (u v : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < u i ∧ 0 < v i) ∧ (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
  ∃ Q : O, Set.range (fun i => Q (X i)) = signedGroup u 1 ∪ signedGroup v (-1)

-- TASK M458 | 二面体旋转群的符号奇偶性和反排序 | 6.7，命题 6.7 | M437,M201,M202 | 普通 | 三个半转翻转两个坐标，任一零坐标都会产生对跖点。两个轨道因此各有四点。由指数势的双曲函数展开，翻转一轨道的奇偶性严格改进同号情形。异号时交换第二轨道两坐标，比较跨轨道两个平方参数得到反排序。若第一轨道两坐标平方相等，作守和扰动并用驻点条件推出另一轨道也相等。
def M458 : Prop :=
  ∀ X : Points 8, Realizable X → containsD2 X →
    ∃ u v, twoParity X u v ∧ ∀ i j, (u i-u j)*(v i-v j) ≤ 0 ∧ (u i = u j ↔ v i = v j)

def deviationsD2 (X : Points 8) (t : Fin 3 → ℝ) :=
  (∑ i, t i) = 0 ∧ (∀ i, |t i| < 1/3) ∧
    twoParity X (fun i => 1/3+t i) (fun i => 1/3-t i)

-- TASK M459 | 两个符号轨道在二设计约束下的单指数比较 | 6.7，根的运动 | M406,M205 | 普通 | 保持三个偏差的平方和不变，将三次乘积的绝对值降到零。先核对三次方程沿途始终有三个实根且偏差不越界。内部能量由平方根数据的三节点差商处理；跨轨道四根的首一多项式只有一次项系数变化，用带两个零点的指数和符号判断严格下降。重根端点取连续极限，同一终点构型适用于所有指数。
def M459 : Prop :=
  ∀ (X : Points 8) t, Configuration X → deviationsD2 X t → (∏ i, t i) ≠ 0 →
    ∃ (Y : Points 8) (w : Fin 3 → ℝ), Configuration Y ∧ deviationsD2 Y w ∧
      (∑ i, w i ^ 2) = (∑ i, t i ^ 2) ∧ (∏ i, w i) = 0 ∧
      ∀ s : ℝ, 0 < s → Energy (dot (expPot s)) Y < Energy (dot (expPot s)) X

-- TASK M460 | 具有二面体旋转的最低者不是二设计 | 6.7，命题 6.7 | M458,M459,M444,M446,M201 | 普通 | 两轨道二阶矩为对角阵，二设计要求对应坐标平方和均为三分之二。写成正负偏差，由共同单指数改进排除乘积非零。某个偏差为零时该轴对应的正负高度层都是正方形。用最优相位取交错位置，再由高度三分之一处导数严格为正得到更低能量。两个改进均须在相同正谱势下比较。
def M460 : Prop :=
  ∀ X : Points 8, Realizable X → containsD2 X → ¬Design2 X

def properPart (X : Points n) : Set (E → E) :=
  {g | ∃ Q : O, LinearMap.det Q.toLinearEquiv.toLinearMap = 1 ∧ g = Q ∧ Preserves X g}
def properType (X : Points n) (H : Set (E → E)) :=
  ∃ Q : O, properPart (fun i => Q (X i)) = H

-- TASK M461 | 有限保向子群的三种低阶可能 | 6.8，定理 6.8 | M411 | 普通 | 满秩保证保持全部标号的正交变换只能是恒等，完整群因而忠实作用在有限集合上。将有限阶保向变换写成绕轴旋转，用适当幂把原始旋角化成标准旋角。若不存在高阶旋转，每个非恒等元都是半转，元素自逆使群交换。两半转交换迫使轴相同或垂直，两个垂直轴又给第三轴，三种保向子群即穷尽。
def M461 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ X : Points n, Realizable X →
    (FullGroup X).Finite ∧ (¬hasHigh X → properType X C1 ∨ properType X C2 ∨ properType X D2)

-- TASK M462 | 平凡保向子群的反向扩张 | 6.8，定理 6.8 | M434,M437,M440,M102 | 普通 | 反向元素构成一个陪集，保向子群平凡时至多一个反向元素，其平方为恒等。中心反演被七点奇数性和八点对跖排除分别否定。仅剩平面反射，七点镜面固定五点以上将回到双锥，与保向子群平凡矛盾；八点用镜面固定点数定理。最后逐一把面上单点及面外点对写入完整群轨道表。
def M462 : Prop :=
  (∀ X : Points 7, Realizable X → properType X C1 →
    HasType X C1 [1,1,1,1,1,1,1] ∨ HasType X Cs [1,1,1,2,2] ∨ HasType X Cs [1,2,2,2]) ∧
  ∀ X : Points 8, Realizable X → properType X C1 →
    Trivial X ∨ HasType X Cs [1,1,1,1,2,2] ∨ HasType X Cs [1,1,2,2,2]

-- TASK M463 | 单一半转轴的反向扩张 | 6.8，定理 6.8 | M457,M126,M202,M437,M201 | 普通 | 每个反向元素都保持唯一半转轴。若逐点保持此轴，水平部分为反射，与半转相乘给垂直镜面。若反转此轴，水平部分为旋转，平方只可能为恒等或半转；前者导致中心反演，后者使完整群为四重旋转反射群。七点按轨道奇偶性排除，八点用驻点定理。无反向扩张时直接数轴上点及半转点对。
def M463 : Prop :=
  (∀ X : Points 7, Realizable X → properType X C2 →
    HasType X C2 [1,2,2,2] ∨ ∃ Q : O, FullGroup (fun i => Q (X i)) = C2v) ∧
  ∀ X : Points 8, Realizable X → properType X C2 →
    HasType X C2 [2,2,2,2] ∨ FullIsC2v X

-- TASK M464 | 两个垂直镜面的轨道数 | 6.8，定理 6.8 | M434,M437,M440 | 普通 | 两镜面交轴上只有极点，其余点若在某个镜面上给两点轨道，否则给四点轨道。七点恰有一个轴点，三个二点轨道迫使一面至少固定五点，与双锥完整群冲突。八点无轴点，两面分别固定二或四点，逐一解轨道数方程。必须保留四个二点轨道的可能性，不能提前使用后续排除定理。
def M464 : Prop :=
  (∀ X : Points 7, Realizable X → (∃ Q : O, FullGroup (fun i => Q (X i)) = C2v) →
    HasType X C2v [1,2,4]) ∧
  ∀ X : Points 8, Realizable X → FullIsC2v X →
    HasType X C2v [4,2,2] ∨ HasType X C2v [2,2,2,2]

-- TASK M465 | 三条半转轴的正规化与轨道 | 6.8，定理 6.8 | M458,M437 | 普通 | 在二面体旋转群作用下轨道均长二或四，故七点不可能。八点已有两个相反符号的非退化轨道。正规化该旋转群的反向变换必须置换三条轴，其置换平方恒等。恒等置换引入中心反演，换位则符号乘积为正，分别保持两轨道。将交换轴的反射与旋转群合并并选取标准坐标，辨认完整群及两个四点轨道。
def M465 : Prop :=
  (∀ X : Points 7, Realizable X → ¬properType X D2) ∧
  ∀ X : Points 8, Realizable X → properType X D2 → HasType X D2 [4,4] ∨ HasType X D2d [4,4]

-- TASK M466 | 七点与八点的完整候选表 | 6.8，定理 6.8 | M442,M443,M447,M452,M461,M462,M463,M464,M465 | 普通 | 对两个点数先分有无高阶旋转，分别调用双锥、交错双三角环和正方反棱柱的完整群结论。其余按保向子群的三个可能性及反向陪集逐一代入，核对轨道数、次序及审定类型。此处只交付必要候选，保留七点一固定点镜面及八点所有待排分支，八点平凡群也必须出现于析取中，维数与实现另行验收。
def M466 : Prop := Sphere.Candidates

end Sphere.Tasks
