import SphereTasks.Common
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Powerset

noncomputable section
open Classical
open scoped RealInnerProductSpace BigOperators ContDiff
open MeasureTheory
namespace Sphere.Tasks

variable {n : ℕ}

def dGram (X : Points n) (i j : Fin n) := ⟪X i, X j⟫
def cubeNorm (X : Points n) : ℝ := ∑ i, ∑ j, dGram X i j ^ 3
def thirdZero (X : Points n) : Prop :=
  ∀ a b c : Fin 3, (∑ i, X i a * X i b * X i c) = 0
def design7 (X : Points 7) := UnitPoints X ∧ IsDesign2 X
def design8 (X : Points 8) := Configuration X ∧ Design2 X
def projCondition (n : ℕ) (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, P i j = P j i) ∧ (∀ i j, ∑ k, P i k * P k j = P i j) ∧
  (∀ i, ∑ j, P i j = 0) ∧ ∀ i, P i i = 3 / (n : ℝ)

-- TASK M301 | 二设计的投影刻画 | 2.5，正交投影 | - | 普通 | 把有标号的二设计变成只含标量的矩阵方程，以后取互补和定量收紧都可使用。正向将二阶矩代入两行的内积，将质心代入行和。逆向先由对角和求迹，再从对称幂等性得秩三，取像空间的标准正交基作行，按点数开方缩放。这里允许重合，只用单位长度，正点数保证缩放合法。
def M301 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : Fin n → Fin n → ℝ, projCondition n P ↔
    ∃ X : Points n, UnitPoints X ∧ IsDesign2 X ∧ ∀ i j, P i j = 3 / (n : ℝ) * dGram X i j

def gapEntry (X : Points n) (q : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else q - dGram X i j

-- TASK M302 | 内积上界与行矩恒等式 | 2.5，非负矩阵 | M301 | 普通 | 由内积上限减去非对角元，得到非负矩阵。将它在常向量、原投影像和余下正交补上分别展开，两因子的乘积只留下常向量项。反向消去常矩阵，核对行和及对角后使用投影刻画。上限处的零元必须保留，方程同时适用于同行平方和与异行乘积和，后文排除四圈要用后者。
def M302 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (X : Points n) (q : ℝ), UnitPoints X → MaxLe X q →
    let D := gapEntry X q
    IsDesign2 X ↔
    (∀ i, ∑ j, D i j = 1 + ((n : ℝ)-1)*q) ∧
    ∀ i j, ∑ k, (D i k - if i = k then 1-q else 0) *
      (D k j - if k = j then 1-q-(n : ℝ)/3 else 0) = q*((n : ℝ)*q+(n : ℝ)/3)

def dual7 (X Y : Points 7) := ∀ i j, i ≠ j → dGram Y i j = -1/3 - dGram X i j

-- TASK M303 | 七点互补设计与分离 | 2.5、4.1.1 | M301,M101 | 普通 | 对七点投影同时去掉常向量及原像，检查所得矩阵的对角仍为七分之三，应用逆向构造而不预设点互异。互补设计的内积不小于负一，推出原设计中不同标号的内积至多三分之二，故两组均互异。再取一次互补恢复全部 Gram 元素，依同 Gram 判据得到原全等类。
def M303 : Prop :=
  ∀ X : Points 7, design7 X → Configuration X ∧ MaxLe X (2/3) ∧
    ∃ Y : Points 7, design7 Y ∧ dual7 X Y ∧
      ∀ Z : Points 7, design7 Z → dual7 Y Z → shape Z = shape X

abbrev Form3 := Fin 3 → Fin 3 → ℝ
def tracelessSym (A : Form3) := (∀ i j, A i j = A j i) ∧ ∑ i, A i i = 0
def qact (A : Form3) (x : E) : E := WithLp.toLp 2 (fun i => ∑ j, A i j * x j)
def vanishesForm (X : Points n) (A : Form3) := ∀ i, ⟪X i, qact A (X i)⟫ = 0
def affineFull (X : Points n) : Prop :=
  ∀ (b : E) (c : ℝ), (∀ i, ⟪X i,b⟫ = c) → b = 0 ∧ c = 0
def degenerateForm (X : Points n) : Prop :=
  ∃ A : Form3, tracelessSym A ∧ A ≠ 0 ∧ vanishesForm X A ∧ ∃ b : E, b ≠ 0 ∧ qact A b = 0

-- TASK M304 | 二次型在有限点集上的取值 | 2.5，二次型的取值 | - | 普通 | 为三设计分类和第四矩估计同时保留一般仿射情形。把五维无迹对称矩阵空间映至点值空间，再模去常量与三个一次坐标。仿射满维保证被模去的维数为四，所以原像的维数至少为九减点数。三设计时各取值向量垂直于这四列，法向投影消失就等于自身消失。另须说明无迹条件去掉一个维数。
def M304 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ X : Points n, UnitPoints X → affineFull X →
    ∃ A : Fin (9-n) → Form3, LinearIndependent ℝ A ∧ ∀ j, tracelessSym (A j) ∧
      (∃ (c : ℝ) (b : E), ∀ i, ⟪X i,qact (A j) (X i)⟫ = c + ⟪X i,b⟫) ∧
      (IsDesign2 X → thirdZero X → vanishesForm X (A j))

-- TASK M305 | 三设计何时有奇异消失二次型 | 2.5，奇异矩阵 | M304 | 普通 | 七点时至少已有两个独立消失二次型。八点时如有两条相同无向直线，取相应指标之差，证明它投到常量与一次坐标空间的平方长度至多三分之二的倒数，严格小于二。故核再增一维。在核中取二维圆，行列式沿相反方向变号，用连续性取得非零奇异矩阵。允许两点重合或对跖。
def M305 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ X : Points n, UnitPoints X → IsDesign2 X → thirdZero X →
    (n = 7 ∨ ∃ i j, i ≠ j ∧ (X i = X j ∨ X i = -X j)) → degenerateForm X

-- TASK M306 | 奇异二次型的坐标支集 | 2.5，消失方程 | - | 普通 | 对非零奇异无迹二次型按特征方向选轴，非零特征值互为相反数，将对应两轴再旋转四十五度，使消失条件成为两水平坐标乘积为零。每个坐标的平方和大于二，若只有三项非零，利用一、三次幂和为零推出三项乘积为零。于是两支集互斥且各至少四项，七点不可能，八点恰分两组。
def M306 : Prop :=
  ∀ n : ℕ, n = 7 ∨ n = 8 → ∀ X : Points n, UnitPoints X → IsDesign2 X → thirdZero X →
    degenerateForm X → n = 8 ∧ ∃ Q : O, (∀ i, Q (X i) 0 * Q (X i) 1 = 0) ∧
      ∀ a : Fin 3, a ≠ 2 → {i | Q (X i) a ≠ 0}.ncard = 4

def signs4 (j : Fin 4) (a : Fin 3) : ℝ :=
  (![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]] : Fin 4 → Fin 3 → ℝ) j a
def center4 (Y : Points 4) : E := (1/4 : ℝ) • ∑ j, Y j
def axis4 (Y : Points 4) (a : Fin 3) : E := (1/4 : ℝ) • ∑ j, signs4 j a • Y j

-- TASK M307 | 四点的质心与配对分解 | 2.5，四点组 | - | 普通 | 把四点的四行符号显式写出，逐列取平均并用列正交性反演。展开等长条件，常数项给平方和，三个非常数项给交叉内积。两点若同列同号，其和为两倍的相应中点，从而恢复六条边。证明任意行置换只置换三列并反转偶数列，保证以后按长度排序和重标号合法。半径可为零。
def M307 : Prop :=
  ∀ (Y : Points 4) (r : ℝ), (∀ i, ‖Y i‖ = r) →
    let c := center4 Y
    let u := axis4 Y
    (∀ i, Y i = c + ∑ a, signs4 i a • u a) ∧
    ‖c‖^2 + ∑ a, ‖u a‖^2 = r^2 ∧
    (∀ i j k, i ≠ j → j ≠ k → k ≠ i → ⟪u j,u k⟫ = -⟪c,u i⟫) ∧
    (∀ i j a, i ≠ j → signs4 i a = signs4 j a →
      dGram Y i j = 2 * ‖c + signs4 i a • u a‖^2 - r^2) ∧
    ∀ σ : Equiv.Perm (Fin 4), ∃ π : Equiv.Perm (Fin 3), ∃ l : Fin 4,
      ∀ i a, signs4 (σ i) a = signs4 l a * signs4 i (π a)

-- TASK M308 | 球面二次函数的七个驻点 | 4.1.1，定理 4.1 | - | 普通 | 若一个非常数二次函数有七个不同球面驻点，将一次项按二次型的特征空间分解。在非零分量上除以乘子与特征值的差，清分母得次数为非零分量数两倍的多项式。零分量处单独计数，每个一维例外空间至多补两点。因此必须有二维重根空间，全部非极点落在同一纬圈。一并处理一次项为零。
def M308 : Prop :=
  ∀ (X : Points 7) (A : Form3) (b : E), Configuration X → tracelessSym A →
    (A ≠ 0 ∨ b ≠ 0) → (∀ i, ∃ t : ℝ, qact A (X i) + b = t • X i) →
    ∃ (e : E) (z : ℝ), ‖e‖ = 1 ∧ ∀ i, X i = e ∨ X i = -e ∨ ⟪X i,e⟫ = z

def dSecond (X v : Points n) (a b : Fin 3) : ℝ :=
  ∑ i, (X i a * v i b + v i a * X i b)


-- TASK M309 | 七点二设计的八个独立约束 | 4.1.1，定理 4.1 | M303,M308 | 普通 | 把微分满秩表述为任意质心变化及对称无迹二阶矩变化都能由切向速度给出。若不满，取正交于像的非零向量与无迹矩阵，逐点作切向变分便得到同一二次函数的七个驻点。分类所得纬圈连同零、一或两个极点分别计算高度和与平方和，均违反二设计条件。结论覆盖全体设计而非单一参照。
def M309 : Prop :=
  ∀ X : Points 7, design7 X → ∀ (b : E) (A : Form3), tracelessSym A →
    ∃ v : Points 7, Tangent X v ∧ (∑ i, v i) = b ∧ dSecond X v = A

abbrev Gram7 := Fin 7 → Fin 7 → ℝ
def labeledDesigns : Set Gram7 := {G | ∃ X : Points 7, design7 X ∧ G = dGram X}

-- TASK M310 | 七点标号设计的紧光滑三维空间 | 4.1.1，定理 4.1 | M309,M129,M130,M101 | 普通 | 使用带标号的 Gram 矩阵，保留所有标号而只除去共同正交变换。满秩条件和隐函数定理先给球面乘积内六维流形，再取旋转的局部截面；Gram 微分在截面上单射，选三个独立坐标作光滑参数和局部逆。紧性由球面乘积、矩等式闭性及 Gram 映射连续性推出，以排除远处其它局部分支。
def M310 : Prop :=
  IsCompact labeledDesigns ∧ ∀ G ∈ labeledDesigns,
    ∃ (U : Set E) (V : Set Gram7) (p : E → Gram7) (r : Gram7 → E),
      IsOpen U ∧ IsOpen V ∧ (0 : E) ∈ U ∧ G ∈ V ∧ p 0 = G ∧
      ContDiffOn ℝ ∞ p U ∧ ContDiffOn ℝ ∞ r V ∧
      p '' U = V ∩ labeledDesigns ∧ ∀ x ∈ U, r (p x) = x

def oneMirror (X : Points 7) := ∃ u, Mirror X u ∧ (fixed X u).ncard = 1
def hasHalf7 (X : Points 7) := ∃ u, ‖u‖ = 1 ∧ Preserves X (halfTurn u)

-- TASK M311 | 互补变换下的三阶矩与对称 | 4.1.2 | M303,M121 | 普通 | 展开互补内积的三次幂，代入二设计已知的一、二阶矩，记得有序点对还包括七个对角项。两个 Gram 矩阵由常矩阵和单位阵相差一个负号，同一置换保持两者。对交换三对的对合，把七维置换表示分成常向量及两块三维像空间，分别计数负特征值，得到半转与单固定点镜像互换。
def M311 : Prop :=
  ∀ X Y : Points 7, design7 X → design7 Y → dual7 X Y →
    cubeNorm X + cubeNorm Y = 49/9 ∧ (oneMirror X ↔ hasHalf7 Y) ∧
    ∀ σ : Equiv.Perm (Fin 7), (∀ i j, dGram X (σ i) (σ j) = dGram X i j) ↔
      ∀ i j, dGram Y (σ i) (σ j) = dGram Y i j

-- TASK M312 | 七点三设计不存在及三阶矩两端严格界 | 4.1.2，命题 4.2 | M303,M305,M306,M311,M121 | 普通 | 将有序内积立方和按三个坐标展开成三阶矩各分量的平方和。若其消失，奇异消失二次型迫使两个互不相交的坐标支集至少占八个标号，与七点矛盾。再对互补设计应用同一个正性结论，利用两个平方和相加的恒等式得到严格上界。此步不假定任何手性或镜面对称。两端均不容许取等。
def M312 : Prop :=
  ∀ X : Points 7, design7 X → ¬thirdZero X ∧ 0 < cubeNorm X ∧ cubeNorm X < 49/9

def halfHeights (X : Points 7) (z : Fin 3 → ℝ) : Prop :=
  ∃ Q : O, ∃ θ : Fin 3 → ℝ, Set.range (fun i => Q (X i)) =
    {p | p = xyz 0 0 1 ∨ ∃ i : Fin 3, ∃ j : Fin 2, p = polar (z i) (θ i + j.val*Real.pi)}

-- TASK M313 | 半转二设计的高度参数 | 4.1.3 | M303 | 普通 | 半转固定点只能是两极，利用互异性与奇数点数得到唯一极点。将其置于北极，分别读取质心、轴向二阶矩和水平无迹矩。检查水平权重总和为七分之三且各项不超过一，闭合的双角向量构成非退化三角形。相同高度资料下三角形只差正交变换，半角的二义性仅交换点对内的标号。
def M313 : Prop :=
  ∀ X : Points 7, design7 X → hasHalf7 X →
    ∃ z : Fin 3 → ℝ, halfHeights X z ∧ (∑ i, z i) = -1/2 ∧ (∑ i, z i ^ 2) = 2/3 ∧
      ∀ Y : Points 7, design7 Y → halfHeights Y z → shape Y = shape X

-- TASK M314 | 半转轨道的三阶矩公式 | 4.1.3 | - | 普通 | 把三阶张量分成纯竖直分量与三个具有单个竖直指标的矩阵，先分离矩阵的迹和无迹分量。对双角三角形使用闭合关系，消去两两内积，把平方范数写成高度根多项式导数加权的和。以三个高度的乘积作参数，由根多项式递推至六次幂和，整理为一个二次式，重复高度无须除以根差。
def M314 : Prop :=
  ∀ (X : Points 7) z, design7 X → halfHeights X z →
    let p := ∏ i, z i
    cubeNorm X = 144*p^2 + 20*p + 149/144

-- TASK M315 | 半转或单固定点镜像下的三阶矩范围 | 4.1.3 | M311,M313,M314,M303,M320 | 普通 | 质心与平方和把高度限制在平面圆上，按相差三分之一周的三个余弦给出参数，显式求高度乘积的两端。证明三阶矩二次式在这段区间严格增加，认出下端两高度重合的构型，使用双角三角形唯一性恢复全等类。单固定点镜像用互补变换转回半转，只转移区间，不混淆两端等号。
def M315 : Prop :=
  ∀ X : Points 7, design7 X → hasHalf7 X ∨ oneMirror X →
    49/18-343*Real.sqrt 14/648 ≤ cubeNorm X ∧ cubeNorm X ≤ 49/18+343*Real.sqrt 14/648 ∧
    (hasHalf7 X → (cubeNorm X = 49/18-343*Real.sqrt 14/648 ↔ shape X = shape reference7))

def achiral7 (X : Points 7) : Prop :=
  ∃ Q : O, LinearMap.det Q.toLinearEquiv.toLinearMap = -1 ∧ Preserves X Q

-- TASK M316 | 非手性七点设计的镜面 | 4.1.4 | M303 | 普通 | 反向正交对称在七个标号上的置换必有奇长度循环。取对应奇数次幂仍反向，且固定一个球面点，限制到其垂直平面就是反射。固定点数为奇数，若仅一对在面外，法向二阶矩至多为二，若全部固定则为零。排除这两种可能后，余下的两个固定点数分别交给不同的矩估计。
def M316 : Prop :=
  ∀ X : Points 7, design7 X → achiral7 X →
    oneMirror X ∨ ∃ u, Mirror X u ∧ (fixed X u).ncard = 3

def mirrorParameter (X : Points 7) (a : ℝ) : Prop :=
  ∃ u, Mirror X u ∧ (fixed X u).ncard = 3 ∧
    a = ‖∑ i, (if ⟪X i,u⟫ > 0 then X i - ⟪X i,u⟫ • u else 0)‖^2

-- TASK M317 | 三固定点镜像的单参数重构 | 4.1.4 | M303 | 普通 | 把两个面外点对投影到镜面，证明投影和非零并沿实轴定向。用三个圆周点的初等对称式和单位模条件求投影差的平方，除复共轭和交换两对外均唯一，给出参数上下界。展开纯水平三阶张量及含两个法向指标的分量，代入消元结果，验证三次多项式。此题只主张存在参数的重构唯一。
def M317 : Prop :=
  ∀ (X : Points 7) (a : ℝ), design7 X → mirrorParameter X a →
    1/2 - Real.sqrt 14/9 ≤ a ∧ a ≤ 1/2 + Real.sqrt 14/9 ∧
    cubeNorm X = -18*a^3+27*a^2-45*a/8+149/144 ∧
    ∀ Y, design7 Y → mirrorParameter Y a → shape Y = shape X

def triangles7 (a b θ : ℝ) : Points 7 := fun i =>
  if i.val = 0 then xyz 0 0 1 else if i.val ≤ 3 then polar a (((i.val : ℝ)-1)*(2*Real.pi/3))
  else polar b (((i.val : ℝ)-4)*(2*Real.pi/3) + θ)
def ring7 := triangles7 ((-1+Real.sqrt 7)/6) ((-1-Real.sqrt 7)/6) (Real.pi/3)

-- TASK M318 | 非手性二设计的唯一三阶矩极小者 | 4.1.4，定理 4.3 | M315,M316,M317 | 普通 | 在三固定点分支中把三次式减去候选最低值，分解成一次正因子与参数差的平方。对两层交错三角环逐项验证二设计及镜面对称，计算其参数恰是二重根。由参数重构得到等号唯一性，再严格比较半转分支的下界。只在有反向对称的设计上取极值，不对其余手性构型作断言。
def M318 : Prop :=
  design7 ring7 ∧ achiral7 ring7 ∧ cubeNorm ring7 = 49/18-7*Real.sqrt 21/16 ∧
  ∀ X, design7 X → achiral7 X → cubeNorm ring7 ≤ cubeNorm X ∧
    (cubeNorm X = cubeNorm ring7 ↔ shape X = shape ring7)

def hasOpposite (X : Points n) : Prop := ∃ i j, i ≠ j ∧ X i = -X j

-- TASK M319 | 有对跖点对的七点设计 | 4.1.5，命题 4.4 | M303 | 普通 | 去掉两极后先分解余五点的 Gram 矩阵，用核中垂直于常向量的单位向量和小特征值向量组装五个单位复数。由前两次幂和及单位圆上对称函数间的关系求三次幂和的模。把内积逐项立方，补回五个对角修正。对跖两极的三阶张量相消，所以所得数值即为完整设计的三阶矩平方范数。
def M319 : Prop :=
  ∀ X : Points 7, design7 X → hasOpposite X → cubeNorm X = 149/144

def qRef := dGram reference7 1 3
def activeRef : Fin 4 → Fin 7 × Fin 7 := ![(1,3),(1,5),(2,4),(2,6)]

-- TASK M320 | 七点参照的矩、标号与活跃边 | 4.2，候选构型 | - | 普通 | 依审定题面把极轴放在第一坐标，按实际标号验算长度、质心和二阶矩。原稿按另一顺序列出矩形顶点，必须先做标号置换再比较活跃边。按点对来源列内积，用正根平方比较固定最大值范围和重数。通过极点相邻的同值边识别极轴和另两点连线，排除额外正交对称，复核轨道大小。
def M320 : Prop :=
  Configuration reference7 ∧ IsDesign2 reference7 ∧ HasType reference7 C2v [1,2,4] ∧
  MaxEq reference7 qRef ∧ 0.270701822747182 < qRef ∧ qRef < 0.270701822747184 ∧
  (InnerValues reference7).ncard = 8 ∧
  ∀ i j, i < j → (dGram reference7 i j = qRef ↔ (i,j) ∈ Set.range activeRef)

def negativeEdge (X : Points 7) (i j : Fin 7) := dGram X i j ≤ -607/1000

-- TASK M321 | 七点强负内积图的度与短圈 | 4.2，矩方程 | M302,M303,M320 | 普通 | 只在最大内积不超过参照值时连接低于或等于负阈值的点对。逐行用割线上界和固定平方和排除孤点，再用行和排除三条邻边。三角形用三个点的向量和平方排除，四边形用两个公共邻点在间隙矩阵乘积中的贡献排除。等于阈值必须算连边，后续闭区间覆盖可以在该端点重叠。
def M321 : Prop :=
  ∀ X : Points 7, design7 X → MaxLe X qRef →
    (∀ i, {j | negativeEdge X i j}.ncard ∈ Set.Icc 1 2) ∧
    (∀ i j k, negativeEdge X i j → negativeEdge X j k → ¬negativeEdge X k i) ∧
    ∀ i j, i ≠ j → {k | negativeEdge X i k ∧ negativeEdge X j k}.ncard ≤ 1

def activeVariation (v : Points 7) (k : Fin 4) :=
  edgeD reference7 v (activeRef k).1 (activeRef k).2
def designVelocity (v : Points 7) :=
  Tangent reference7 v ∧ Centered v ∧ dSecond reference7 v = 0

-- TASK M322 | 四条活跃边的微分 | 4.2，活跃边的一阶变化 | M309,M310,M320,M129 | 普通 | 将 Gram 微分写成二十一个非对角变量，七个行和与投影微分选出十八行，接上三条活跃边差。按 cert/seven/local7.py 的次序先校正标号，验证矩阵可逆，故三条差在设计切空间模旋转后满秩。对称群平均把四个分量化成相同值，差为零迫使平均微分消失，故四边和精确为零。
def M322 : Prop :=
  (∀ v, designVelocity v → (∑ k, activeVariation v k) = 0 ∧
    ((∀ k, activeVariation v k = 0) → Rotational reference7 v)) ∧
  ∀ z : Fin 4 → ℝ, (∑ k, z k) = 0 → ∃ v, designVelocity v ∧ activeVariation v = z

def nearRef (X : Points 7) : Prop :=
  ∃ σ : Equiv.Perm (Fin 7), ∀ i j, |dGram X (σ i) (σ j) - dGram reference7 i j| ≤ 1/400

-- TASK M323 | 等号邻域内的定量唯一性 | 4.2，二次余项 | M322,M101,M301 | 普通 | 将两组 Gram 相减，行和差为零，投影方程仅余差矩阵平方。取逆矩阵四条活跃行之和，末三列按微分和为零精确消掉。按 cert/seven/local7.py 用五项或六项估计其余分量，再由活跃差非正得最大误差不超过自身平方的二百六十五倍。闭半径四百分之一内只能为零，从而恢复全等。
def M323 : Prop :=
  ∀ X : Points 7, design7 X → MaxLe X qRef → nearRef X → shape X = shape reference7

-- TASK M324 | 六类图的全域邻域覆盖 | 4.2，有限覆盖 | M321,M302,M320 | 大数值 | 度数和短圈限制把图分成六类，按连通分量的长度和路径或圈逐类覆盖，最后一类再按图自同构排序。用行和、平方和、斜率排序的割线估计与公共邻点乘积收紧，除数触零时只能用正上界。参照 cert/seven/search7.cpp 及 local7.py，非空终止叶须给出同一置换使全部二十一个误差满足闭半径。
def M324 : Prop :=
  ∀ X : Points 7, design7 X → MaxLe X qRef → nearRef X

-- TASK M325 | 七点二设计的最小最大内积 | 4.2，定理 4.5 | M320,M322,M323,M324,M146,M310 | 普通 | 先证参照实际达到所报最大值。任何不超过此值的设计先由六图覆盖进入一个重标号邻域，再由定量估计确定全等，故不能更小。另将四条活跃边的微分秩和正权关系用于光滑设计截面，从一阶增长推出商距离下的局部线性下界。须同时给出可达性、唯一性及局部估计，供后续罚项论证使用。
def M325 : Prop :=
  design7 reference7 ∧ MaxEq reference7 qRef ∧
  (∀ X, design7 X → qRef ≤ maxDot X ∧ (maxDot X = qRef ↔ shape X = shape reference7)) ∧
  ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ X, design7 X → dist (shape X) (shape reference7) < r →
    qRef + c*dist (shape X) (shape reference7) ≤ maxDot X

def squarePair (h θ : ℝ) : Points 8 := fun i =>
  if i.val < 4 then polar (Real.sqrt h) (i.val * (Real.pi/2))
  else polar (-Real.sqrt h) (((i.val : ℝ)-4) * (Real.pi/2) + θ)

def constantHeight (X : Points 8) : Prop :=
  ∃ e : E, ‖e‖ = 1 ∧ ∀ i, ⟪X i,e⟫^2 = 1/3

-- TASK M326 | 不要求各向同性的两层正方形判别 | 4.3，两层判别 | - | 普通 | 恒定的非零绝对高度和质心条件给每层四点。将水平投影除以公共半径，在复平面分层求前两次幂和；用混合二阶矩及三阶矩给出层差，用水平质心及水平各向同性给出层和。每层四个单位复数的前三个初等对称函数消失，故恰为正方形。只要求平方高度在开单位区间，不指定三分之一。
def M326 : Prop :=
  ∀ (X : Points 8) (h : ℝ), Configuration X → 0 < h → h < 1 →
    Centered X → thirdZero X → (∀ i, X i 2 ^ 2 = h) →
    (∀ a b : Fin 3, a ≠ b → ∑ i, X i a * X i b = 0) →
    (∑ i, X i 0 ^ 2) = ∑ i, X i 1 ^ 2 →
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi/4 ∧ shape X = shape (squarePair h θ)

-- TASK M327 | 奇异消失二次型恢复高度 | 4.3，奇异情形 | M306 | 普通 | 在两个互斥的四点支集上分别计算。由一、三次幂和为零把水平坐标写为两组相反数，按配对内高度同号或反号分开使用混合矩。先检查有零高度时两对都为零会违反平方和，再用两水平平方之和为三分之四分解差式，得两平方均为三分之二。这样选出的公共垂轴对两组同时有效。
def M327 : Prop :=
  ∀ X : Points 8, Configuration X → Design3 X → degenerateForm X → constantHeight X

def conic8 (Y : Points 8) (a b : ℝ) (z : Fin 8 → ℂ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧ 1/a^2 + 1/b^2 = 1 ∧ Function.Injective z ∧
  ∀ i, ‖z i‖ = 1 ∧ Y i 2 ≠ 0 ∧ Y i 0 = a*(z i).re*Y i 2 ∧ Y i 1 = b*(z i).im*Y i 2

-- TASK M328 | 非奇异二次锥的射影参数 | 4.3，非奇异情形 | M304,M305 | 普通 | 二设计保证仿射满维。将消失二次型变号并对角化，取两个正根一个负根；若正根相同则已有恒定绝对高度。其余情况每个点的第三坐标非零，按它缩放后得到椭圆，归一化为单位圆节点。不同标号若给同一节点便落在同一无向直线上，按奇异型存在判据排除，故节点互异。
def M328 : Prop :=
  ∀ X : Points 8, Configuration X → Design3 X → ¬degenerateForm X → ¬constantHeight X →
    ∃ (Q : O) (a b : ℝ) (z : Fin 8 → ℂ), conic8 (fun i => Q (X i)) a b z

def nodeCoeff (z : Fin 8 → ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^(8-k) * ∑ s ∈ (Finset.univ : Finset (Fin 8)).powersetCard (8-k), ∏ i ∈ s, z i
def nodeDeriv (z : Fin 8 → ℂ) (i : Fin 8) := ∏ j ∈ Finset.univ.erase i, (z i-z j)

-- TASK M329 | 二次锥上八节点的两条系数关系 | 4.3，整除消元 | - | 普通 | 三次齐次式的七个频率给出 Vandermonde 零空间，用插值首项求仅差常数的权重。平方后由八节点得一次整除关系，再将四个二阶矩和代入根多项式的对数导数得反向同余式。按原文消去商多项式，核对微分方程的常数项和二次项。系数按首一多项式升幂编号，保留未平方的权重关系。
def M329 : Prop :=
  ∀ (Y : Points 8) a b z, Configuration Y → Design3 Y → conic8 Y a b z →
    let B : ℝ := (a^2-b^2)/4
    let C : ℝ := 1+(a^2+b^2)/2
    let p := nodeCoeff z
    (∃ K : ℂ, K ≠ 0 ∧ ∀ i, (Y i 2 : ℂ)^3 * nodeDeriv z i = K*(z i)^3) ∧
    120*(B : ℂ)^2*p 3 = 20*(B : ℂ)*(11*(C : ℂ)-24)*p 1 ∧
    120*(B : ℂ)^2*p 5 = (146*(C : ℂ)^2-564*(C : ℂ)+459)*p 1

-- TASK M330 | 单位圆根的奇次项消失与半转 | 4.3，奇次系数 | M329 | 普通 | 由八个根的单位模得到首尾相对的系数绝对值相等。用锥面参数的约束把两条实系数平方差分解为严格正项，故一次系数必须消失，三、五、七次随之消失。偶式的根成相反数对，原始三阶矩权重式中导数和节点立方同时变号，推出配对高度相等，半转保持真实点集。最后验证该变换保留第三坐标。
def M330 : Prop :=
  ∀ (Y : Points 8) a b z, Configuration Y → Design3 Y → conic8 Y a b z →
    Preserves Y (halfTurn (xyz 0 0 1))

-- TASK M331 | 半转后从混合三阶矩确定轴 | 4.3，等绝对高度 | - | 普通 | 先从四个半转轨道的一、三次幂和把有符号高度分成两对。若两组高度绝对值不同，两个二次方程确定其余坐标平方。射影方向互异排除零水平坐标以及翻转高度后水平符号积不变的情况。利用混合三阶矩为零比较两组三坐标平方的乘积，展开差式后必有一个方向的平方恒为三分之一。
def M331 : Prop :=
  ∀ (Y : Points 8) a b z, Configuration Y → Design3 Y → conic8 Y a b z →
    Preserves Y (halfTurn (xyz 0 0 1)) → constantHeight Y

-- TASK M332 | 双层正方形的矩和最大内积 | 4.3、4.4.6，充分性 | - | 普通 | 两层在各自平面内按直角旋转相消，分别核对一次和三次的纯水平部分，以及带一个或两个竖直指标的项。由平方高度三分之一得到完整的各向同性二阶矩。相邻边达到三分之一，跨层内积用余弦不超过一估计。反射与四分之一周转动只是在基本区间重新选相对角，两个端点都包括。
def M332 : Prop :=
  ∀ X : Points 8, Configuration X → Squares X → Design3 X ∧ MaxEq X (1/3)

-- TASK M333 | 八点三设计分类 | 4.3，定理 4.6 | M326,M327,M328,M330,M331,M332 | 普通 | 对任意三设计按核中是否存在非零奇异矩阵分支，非奇异分支还需区分两个正特征值是否相等。各支得到的是某条轴上的恒绝对高度，先选该轴作为第三轴，再核对矩条件在正交变换下保持，用两层判别恢复正方形。把重排后的等式转为审定点集等式，反向由构型的实际矩直接推出。
def M333 : Prop := Sphere.Theorem46

def fourSubsets := (Finset.univ : Finset (Fin 8)).powersetCard 4
def fourHeight (X : Points 8) (I : Finset (Fin 8)) : ℝ := 3*‖∑ i ∈ I, X i‖^2/16
def fourMoment (X : Points 8) (k : ℕ) : ℝ := (∑ I ∈ fourSubsets, fourHeight X I ^ k)/2
def bestHeight (X : Points 8) (h : ℝ) : Prop :=
  (∃ I ∈ fourSubsets, fourHeight X I = h) ∧ ∀ I ∈ fourSubsets, fourHeight X I ≤ h
def capped8 (X : Points 8) := design8 X ∧ MaxLe X (1/3)

-- TASK M334 | 三十五个互补划分的前两矩 | 4.4.1、4.4.2 | M301 | 普通 | 用三倍原内积作新边权，将每个四点组的高度量写成常数加六条边权和。由二设计投影给出高度范围，互补两组的和相反，故对全部七十组求和后除二。二次项按同一条边、相交两边和不交两边计数，逐项核对出现次数。保留高度达到最大值的实际四点集以便选择坐标。本步无须限制最大内积。
def M334 : Prop :=
  ∀ X, design8 X → fourMoment X 1 = 15 ∧ fourMoment X 2 = 9 ∧
    ∃ h, bestHeight X h ∧ h ≤ 1

-- TASK M335 | 三次幂和与最大高度下界 | 4.4.2，式 (1) | M334,M301 | 普通 | 先固定重复边求出相邻与不相邻边的加权和，互异三边只留下三角形、星形和道路三类。以迹、行上的 Newton 恒等式及中间边计数求和。用缩放内积不超过一将第三矩改写成常数加非负项，再对最大值与各项差乘一次式平方求和，保留四分之三的闭下界。未缩放的三次矩须乘二十七。
def M335 : Prop :=
  ∀ X, capped8 X → fourMoment X 3 = 789/128-27*moment X 3/512 ∧
    63/10 ≤ fourMoment X 3 ∧ ∀ h, bestHeight X h → 3/4 ≤ h

def normalizedFour (X : Points 8) (Y Z : Points 4) (h : ℝ) : Prop :=
  (∃ σ : Equiv.Perm (Fin 8), (∀ i : Fin 4, Y i = Real.sqrt 3 • X (σ (Fin.castAdd 4 i))) ∧
    ∀ i : Fin 4, Z i = Real.sqrt 3 • X (σ (Fin.natAdd 4 i))) ∧
  ‖center4 Y‖^2 = h ∧ center4 Z = -center4 Y
def aLen (Y : Points 4) (i : Fin 3) := ‖axis4 Y i‖^2
def beta4 (Y : Points 4) (i : Fin 3) := ⟪center4 Y,axis4 Y i⟫
def betaSum (Y : Points 4) := ∑ i, beta4 Y i ^ 2
def sorted4 (Y : Points 4) :=
  Antitone (aLen Y) ∧ 0 ≤ beta4 Y 0 ∧ 0 ≤ beta4 Y 2
def bestLayers (X : Points 8) (Y Z : Points 4) (h : ℝ) :=
  capped8 X ∧ bestHeight X h ∧ normalizedFour X Y Z h ∧ sorted4 Y ∧ sorted4 Z

-- TASK M336 | 最大四点和与两层的正规坐标 | 4.4.3 | M307,M335 | 普通 | 取实际达到最大值的划分，以两组质心的连线为轴，先对点乘根号三再取四点展开。分别把两组的三个配对按长度降序排列，用偶数次变号把首末轴向系数置为非负。按二阶矩在质心方向的分量求两层系数平方和，交换两层固定较小者。长度并列或某一投影为零时只取弱序。
def M336 : Prop :=
  ∀ X h, capped8 X → bestHeight X h → ∃ Y Z, bestLayers X Y Z h ∧ betaSum Y ≤ betaSum Z

-- TASK M337 | 单层配对界与投影行列式 | 4.4.3，式 (2)、(3) | M307 | 普通 | 固定一层后按配对中点公式把六条边的限制转成三列平方长度及轴向投影的不等式。水平投影后的三个向量线性相关，展开它们的 Gram 行列式并清去高度分母，保留乘积形式。在主余子式下界可能为零时不可直接除；交换两层后同一条结论可复用，无须重新证明另一套公式。
def M337 : Prop :=
  ∀ X Y Z h, bestLayers X Y Z h →
    let U := aLen Y 0
    let V := aLen Y 1
    let W := aLen Y 2
    let b := beta4 Y 0
    let c := beta4 Y 1
    let a := beta4 Y 2
    U+V+W = 3-h ∧ (∀ i, 2*|beta4 Y i| ≤ 2-h-aLen Y i) ∧
    (U*V-a^2)*(h*W-a^2) = (h*U+V*W+2*a^2)*b^2+(h*V+U*W+2*a^2)*c^2+6*a*b*c-(b^2-c^2)^2

def lengthDeviation (Y : Points 4) (h : ℝ) (k : ℕ) :=
  ∑ i, (aLen Y i - (3-h)/3)^k

-- TASK M338 | 两层二阶矩与交换划分限制 | 4.4.3、4.4.4.1 | M307 | 普通 | 在两层内分别展开二阶矩，合并两质心的相反方向，得到投影平方和关系及两层列长离差的差式。每层取同一符号的一对，核对两种相对符号都属于四点划分，用最大性同时控制跨层列向量的内积。再交换各一顶点，直接展开新四点和的范数；这里两个方向都按各自向外的质心取正。
def M338 : Prop :=
  ∀ X Y Z h, bestLayers X Y Z h →
    betaSum Y + betaSum Z = 2*(1-h)*h ∧
    lengthDeviation Y h 2 + 4*betaSum Y = lengthDeviation Z h 2 + 4*betaSum Z ∧
    (∀ i j, |⟪axis4 Y i,axis4 Z j⟫| ≤ 2*h-(aLen Y i+aLen Z j)/2) ∧
    ∀ i j, 4 ≤ 8*(⟪center4 Y,Y i⟫+⟪center4 Z,Z j⟫)

-- TASK M339 | 三十四个交换划分的三次矩约束 | 4.4.4.2，式 (7a) | M334,M335,M337,M338 | 普通 | 将其余划分分成十六个单点交换和十八个双点交换。双点交换的两个符号配对求前三次幂和，单点一组用最大值乘平方给三次上界。代回全部划分的矩式，扣除层内边项并核对混合量恰好消掉，得到只含两层长度离差的标量条件。cert/lean/DesignReduction.lean 可核对代数部分，几何前提仍须单独证明。
def M339 : Prop :=
  ∀ X Y Z h, bestLayers X Y Z h →
    let d := 1-h
    0 ≤ 8/225*(254-1347*d-3090*d^2+3400*d^3) +
      (41/5-4*d)*(lengthDeviation Y h 2+lengthDeviation Z h 2) -
      8*(lengthDeviation Y h 3+lengthDeviation Z h 3)

def flat4 (Y : Points 4) (i : Fin 3) :=
  axis4 Y i - (beta4 Y i / ‖center4 Y‖^2) • center4 Y
def mixed4 (Y : Points 4) := ∑ i, beta4 Y i • flat4 Y i

-- TASK M340 | 水平投影与两层方位的共同约束 | 4.4.5，式 (8)、(9) | M307,M335 | 普通 | 先从二阶矩的混合项推出两层加权水平向量相同，水平方向的二次型相加为二倍单位型。把每个点的竖直投影从其内积中扣去，得到同一水平平面上全部十六个跨层不等式。若两层分别取坐标，只允许一个共同正交变换把两组联系起来。此表述保留退化情形，不要求头两列线性无关。
def M340 : Prop :=
  ∀ X Y Z h, bestLayers X Y Z h → mixed4 Y = mixed4 Z ∧
    (∀ v : E, ⟪v,center4 Y⟫ = 0 →
      (∑ i, (⟪flat4 Y i,v⟫^2+⟪flat4 Z i,v⟫^2)) = 2*‖v‖^2) ∧
    ∀ i j, ⟪Y i - (⟪Y i,center4 Y⟫/h) • center4 Y,
      Z j - (⟪Z j,center4 Z⟫/h) • center4 Z⟫ ≤ 1+⟪Y i,center4 Y⟫*⟪Z j,center4 Z⟫/h

-- TASK M341 | 最大四点和远离等号时的排除 | 4.4.6 | M336,M337,M338,M339,M340 | 大数值 | 对高度亏量从二十分之一到四分之一的二十个闭区间，使用两层长度、投影及三次矩限制。依 cert/mirror/design/cover.cpp 和 proof.tree 复核每个子区间覆盖、符号选择和同一相对方位下的交集。下界不够的分母不得用于除法；全部子域都矛盾时才能排除整个范围，公共端点应保留。
def M341 : Prop :=
  ∀ X h, capped8 X → bestHeight X h → ¬(1/20 ≤ 1-h ∧ 1-h ≤ 1/4)

-- TASK M342 | 接近等号时的四个闭区间 | 4.4.7 | M336,M337,M338,M339,M340 | 大数值 | 复用远段已证明的区间包含关系和分支规则，将亏量改为百分之一到二十分之一。原始证书为 cert/mirror/design/near.tree，程序为同目录 cover.cpp 的 CHECK_NEAR 分支。四个根区间均须覆尽，不能从较远区间的空性推断本段结论。低端与解析估计重叠，高端与远段重叠。
def M342 : Prop :=
  ∀ X h, capped8 X → bestHeight X h → ¬(1/100 ≤ 1-h ∧ 1-h ≤ 1/20)

def smallLayers (X : Points 8) (Y Z : Points 4) (h : ℝ) :=
  capped8 X ∧ normalizedFour X Y Z h ∧ sorted4 Y ∧ sorted4 Z ∧ 0 < 1-h ∧ 1-h ≤ 1/100

-- TASK M343 | 近端短列投影的二次界 | 4.4.7.1 | M307 | 普通 | 对亏量正且至多百分之一的任一正规两层分解，暂时去掉最大性，只用组内边限制和二阶矩。由前两投影列的最小特征值控制第三列，先用粗界迭代两次，再在缩小范围以二次函数的导数界推出最短列平方长度的一次界。重新代入得到最短水平投影平方和的二次界，第二层按同理处理。
def M343 : Prop :=
  ∀ X Y Z h, smallLayers X Y Z h →
    let d := 1-h
    aLen Y 2 ≤ 2.1*d ∧ beta4 Y 0 ^ 2 + beta4 Y 1 ^ 2 ≤ 2.41*d^2 ∧
    ‖flat4 Y 2‖^2 + ‖flat4 Z 2‖^2 ≤ 7.8*d^2

-- TASK M344 | 近端两层投影的匹配 | 4.4.7.2、4.4.7.3 | M343,M307 | 普通 | 将两组长列的二阶型分为标量和无迹部分，短列投影的二次界限制两无迹部分之和。利用极分解并对第二组作带符号的四分之一周置换，比较两倍转角，推出实际转角的平方界。用二阶正定矩阵的平方根公式估计匹配列之差。这里允许长列交换和变号，要求两列使用同一置换。
def M344 : Prop :=
  ∀ X Y Z h, smallLayers X Y Z h → ∃ (π : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ),
    (∀ i, Sign (s i)) ∧
    (∑ i : Fin 2, ‖flat4 Y (Fin.castSucc i) - s i • flat4 Z (Fin.castSucc (π i))‖^2) < 4.6*(1-h)

-- TASK M345 | 由最大性排除其余正亏量 | 4.4.7.3 | M343,M344,M336,M338 | 普通 | 匹配后从两层各取同一列指定符号的两个点，使用最大四点和得到两组长列之和的平方界。再由平行四边形恒等式及总水平二阶矩，扣除短列投影代价后得到差平方和大于七点八四倍亏量，与匹配上界矛盾。此处必须要求亏量严格为正，等于零的情况交给几何等号恢复。归一化因子须在两侧保持一致。
def M345 : Prop :=
  ∀ X h, capped8 X → bestHeight X h → ¬(0 < 1-h ∧ 1-h ≤ 1/100)

-- TASK M346 | 四点和达到上界的几何恢复 | 4.4.7.3，等号 | M336,M338,M307 | 普通 | 高度达到一时两层的六个轴向系数平方和为零，故每个点沿公共轴的坐标为正一或负一。水平半径等于根号二，利用同层内积上界得循环间隙均至少四分之一周，四个间隙的和强制全取等号。恢复单位尺度并以同一正交变换归约相对角，得到审定两层构型，无须事先假定第三矩消失。
def M346 : Prop :=
  ∀ X, capped8 X → bestHeight X 1 → Squares X

-- TASK M347 | 八点二设计的最小最大内积和全部等号 | 4.4，定理 4.7 | M332,M334,M335,M341,M342,M345,M346 | 普通 | 先把任一超过三分之一的边作为存在性见证。其余情况从最大四点和的上下界得到闭亏量区间，两个有限覆盖与近端解析排除恰好穷尽正亏量，因而高度为一。由几何恢复及反向核对知最大边实际取等，分别交付最大内积的存在性下界、等号必要性与充分性，不把全体二设计误作三设计。
def M347 : Prop := Sphere.Theorem47

def crossBelow (h θ : ℝ) :=
  ∀ i j : Fin 8, i.val < 4 → 4 ≤ j.val → dGram (squarePair h θ) i j < h

-- TASK M348 | 两个分离四边形上的固定点反射 | 4.5，反射轴分类 | M102 | 普通 | 取相反非零高度和基本区间内的扭角，只假设跨层内积严格小于同层相邻内积，故最大边图为两个四圈。含固定顶点的镜像不能交换分支，须分别固定两个质心。比较上下层对称轴的方位，区分扭角为零时两层同时固定顶点的情况。正扭角时必为八分之一周，垂直镜面固定同层另两个点。
def M348 : Prop :=
  ∀ (X : Points 8) (h θ : ℝ) u, Configuration X → 0 < h → h < 1 →
    0 < θ → θ ≤ Real.pi/4 → crossBelow h θ → shape X = shape (squarePair h θ) →
    Mirror X u → (fixed X u).Nonempty → θ = Real.pi/4 ∧ (fixed X u).ncard = 2 ∧
    ∃ v, Perpendicular X u v ∧ (fixed X v).ncard = 2 ∧ Disjoint (fixed X u) (fixed X v)

-- TASK M349 | 二设计的镜面分类和四固定点偏差 | 4.5，定理 4.8 | M347,M348,M122 | 普通 | 在二设计及最大边上限下先归约为双层正方形，正扭角用共同反射轴，零扭角用立方体三个棱方向的带符号置换区分零或四个固定点。另对一般四固定点构型取面外两对投影。分投影平方和是否小于一估计法向矩，利用迹固定得第二矩偏差界，量化部分不附加二设计条件。
def M349 : Prop :=
  (∀ X u, capped8 X → Mirror X u →
    ((fixed X u).ncard = 2 → shape X = shape (antiprism (1/3))) ∧
    ((fixed X u).ncard = 4 → shape X = shape (squarePair (1/3) 0))) ∧
  ∀ (X : Points 8) u q, Configuration X → Mirror X u → (fixed X u).ncard = 4 →
    0 ≤ q → q < 1/3 → MaxLe X q → 20/3 + 3*(1/3-q)^2 ≤ moment X 2

def sqMin : ℝ := 1/(1+2*Real.sqrt 2)
def jointQ : ℝ := (Real.sqrt 17-3)/4
def zeroBlock (X : Points 8) := ∃ I ∈ fourSubsets, (∑ i ∈ I, X i) = 0
def blockDomain (X : Points 8) (q : ℝ) := Configuration X ∧ Centered X ∧ MaxLe X q ∧ zeroBlock X
def boundD (q : ℝ) := 4*(q-1)*(3*q+1)^2*(8*q^2+q-1)/(3*(1+q)^2*(1+2*q))
def boundZ (q : ℝ) := 12*(1/3-3*q^2)^2
def blockBound (q : ℝ) := if q ≤ jointQ then boundD q else boundZ q
def signedGroup (a : Fin 3 → ℝ) (s : ℝ) : Set E :=
  {p | ∃ ε : Fin 3 → ℝ, (∀ i, Sign (ε i)) ∧ (∏ i, ε i) = s ∧
    ∀ i, p i = ε i * Real.sqrt (a i)}
def AsD (X : Points 8) (q : ℝ) :=
  ∃ (Q : O) (a : Fin 3 → ℝ), a 0 = (1+q)/2 ∧ a 1+a 2 = 1-a 0 ∧ a 2 ≤ a 1 ∧
    a 1*a 2 = (1+q)*q^2/(2*(1+2*q)) ∧
    Set.range (fun i => Q (X i)) = signedGroup a 1 ∪ signedGroup (fun i => q^2/a i) (-1)
def AsZ (X : Points 8) (q : ℝ) :=
  ∃ (Q : O) (a b : ℝ), a ≥ b ∧ 0 < b ∧ a*b = q ∧ a^2+b^2 = 1-3*q^2 ∧
    Set.range (fun i => Q (X i)) =
      signedGroup ![(1-a^2)/2,(1-a^2)/2,a^2] 1 ∪ signedGroup ![(1-b^2)/2,(1-b^2)/2,b^2] (-1)

-- TASK M350 | 两个零和四点组的第一段构型 | 4.6.1，第一段 | - | 普通 | 从给定的第一坐标平方及余两根的和、积求根，先验判别式非负与根的正性，包含接合处的重根。将各根取倒数乘最大内积平方得到第二组，证明各坐标平方不超过组内上限。异奇偶符号确定跨组内积为指定两值。验证两组各自中心化，直接从对角框架矩阵计算二阶偏差。
def M350 : Prop :=
  ∀ q, sqMin ≤ q → q ≤ jointQ → (∃ X, AsD X q) ∧
    ∀ X, AsD X q → blockDomain X q ∧ MaxEq X q ∧ frameError X / 2 = boundD q

-- TASK M351 | 第二段构型与公共端点 | 4.6.1，第二段 | - | 普通 | 用两根的和与乘积给出正高度，核对同面、不同面及组内的全部内积，特别验证大根没有突破组内上限。采用第三轴作为高度轴的符号坐标，逐项核对重数和框架矩阵。接合处第一段余两根相等，交换坐标轴并旋转四十五度使两种参数式全等。右端允许重合的高度值，不要求根互异。
def M351 : Prop :=
  (∀ q, jointQ ≤ q → q ≤ 1/3 → (∃ X, AsZ X q) ∧
    ∀ X, AsZ X q → blockDomain X q ∧ MaxEq X q ∧ frameError X / 2 = boundZ q) ∧
    ∀ X, AsD X jointQ ↔ AsZ X jointQ

def blockData (u v : Fin 3 → ℝ) (q : ℝ) : Prop :=
  (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
  (∀ i, u i ∈ Set.Icc 0 ((1+q)/2) ∧ v i ∈ Set.Icc 0 ((1+q)/2) ∧ u i*v i ≤ q^2) ∧
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → u i*v i + u j*v j - u k*v k ≤ q^2
def blockRadius (u v : Fin 3 → ℝ) := ∑ i, (u i+v i-2/3)^2
def blockAxes (X : Points 8) (u v : Fin 3 → ℝ) : Prop :=
  ∃ (Q : O) (I : Finset (Fin 8)), I ∈ fourSubsets ∧ (∑ i ∈ I, X i) = 0 ∧
    (∀ i ∈ I, ∀ j, Q (X i) j ^ 2 = u j) ∧ (∀ j, ∑ i ∈ Iᶜ, Q (X i) j ^ 2 = 4*v j) ∧
    ∀ j k, j ≠ k → ∑ i ∈ I, Q (X i) j * Q (X i) k = 0

-- TASK M352 | 零和分组到三组标量不等式 | 4.6.2 | M307 | 普通 | 对两组作四点正交展开，第一组取配对方向为坐标轴，遇到零列用正交补补足。第二组在这些轴上的投影平方均值也由最大特征值控制。十六条跨组边的上限差归一化为有均匀边际的概率，用独立副本比较符号变号事件，导出三个乘积亏量的三角不等式。非对角框架项仅在下界处暂时舍弃。
def M352 : Prop :=
  ∀ X q, blockDomain X q → 0 < q → ∃ u v, blockAxes X u v ∧ blockData u v q ∧
    8*blockRadius u v ≤ frameError X/2

-- TASK M353 | 海伦乘积的符号 | 4.6.3，式 (5) | - | 普通 | 只用两组总和约束、乘积上限及亏量的三角不等式。把三个坐标差重排到最大绝对值等于其余两绝对值之和，平方比较相应的三个根号量，证明它们不满足严格三角不等式，海伦乘积非正。再利用三项和为二展开到中心化坐标。允许根号为零，不能在推导中除以最短根号。
def M353 : Prop :=
  ∀ u v q, 0 < q → blockData u v q → (∀ i, 2*q ≤ u i+v i) →
    3*(4*q^2-4/9)^2-(8/3+8*q^2)*blockRadius u v-16*∏ i, (u i+v i-2/3) ≤ 0

-- TASK M354 | 两段共同的半径下界及乘积取等 | 4.6.3、4.6.4 | M353 | 普通 | 在半径不超过目标的假设下，先分别推出两段所需的坐标上界和根号定义域。把三个离差的积用最大离差和平方半径表示，利用单调性给出统一上界，代回海伦式强迫半径相等。核对 cert/mirror/design/heron.py 的两个恒等式。根号全正时追踪平方取等，左端零根另用组内界证明三个乘积均饱和。
def M354 : Prop :=
  ∀ u v q, sqMin ≤ q → q < 1/3 → blockData u v q →
    8*blockRadius u v ≤ blockBound q →
    8*blockRadius u v = blockBound q ∧ ∀ i, u i*v i = q^2

-- TASK M355 | 由乘积取等恢复两个四点轨道 | 4.6.4 | M307 | 普通 | 框架下界取等时在已选坐标下第二组的混合项也消失，结合跨组概率等号，证明符号行之间一一对应，三轴只差置换和符号。逐项乘积等于最大内积平方迫使两组奇偶相反。再按最大离差是否受组内上限约束恢复第一段或第二段根式；接合点两种判别均须成立，不预先假定轴已对齐。
def M355 : Prop :=
  ∀ X q u v, blockDomain X q → sqMin ≤ q → q < 1/3 → blockAxes X u v →
    blockData u v q → (∀ i, u i*v i = q^2) → 8*blockRadius u v = blockBound q →
    frameError X/2 = blockBound q → (q ≤ jointQ → AsD X q) ∧ (jointQ ≤ q → AsZ X q)

-- TASK M356 | 零和四点组约束下的完整二阶矩极值 | 4.6，定理 4.9 | M350,M351,M352,M354,M355,M122 | 普通 | 先由构造保证两段均有实际取等构型，再将任意满足中心化和零和分组的竞争者归入标量半径下界，逐项恢复等号。反向核对重标号与正交变换不改变各矩。在内积上限为三分之一的右端仅给最低值与非唯一的两个例子。不得把此题用于未给出零和四点组的一般中心化构型。
def M356 : Prop :=
  (∀ q, sqMin ≤ q → q < 1/3 →
    (∃ X, blockDomain X q ∧ frameError X/2 = blockBound q) ∧
    ∀ X, blockDomain X q → blockBound q ≤ frameError X/2 ∧
      (frameError X/2 = blockBound q ↔ (q ≤ jointQ ∧ AsD X q) ∨ (jointQ ≤ q ∧ AsZ X q))) ∧
  ∃ X Y, blockDomain X (1/3) ∧ blockDomain Y (1/3) ∧ frameError X = 0 ∧
    frameError Y = 0 ∧ shape X ≠ shape Y

end Sphere.Tasks
