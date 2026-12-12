import SphereTasks.Common

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open MeasureTheory
namespace Sphere.Tasks

/- 四高度构型。点标号按两面各两对依次排列。 -/
def rimRadius (h : ℝ) := Real.sqrt (1 - h^2)

def fourHeights (a b c d : ℝ) : Points 8 :=
  ![xyz (rimRadius a) 0 a, xyz (-rimRadius a) 0 a,
    xyz (rimRadius b) 0 b, xyz (-rimRadius b) 0 b,
    xyz 0 (rimRadius c) c, xyz 0 (-rimRadius c) c,
    xyz 0 (rimRadius d) d, xyz 0 (-rimRadius d) d]

def heightBox (a b c d : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a < 1 ∧ b < 1 ∧ c < 1 ∧ d < 1

def signedHeights (a b c d : ℝ) : Points 8 := fourHeights a (-b) c (-d)

def fourStationary (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  ∀ A B C D : ℝ, HasDerivAt (fun t : ℝ =>
    Energy (dot f) (signedHeights (a+t*A) (b+t*B) (c+t*C) (d+t*D))) 0 0

-- TASK M701 | 四高度的两阶矩与纬度约束 | 10.1.1，式 (10.1) | - | 普通 | 把四对点按所属镜面和高度固定标号，直接核算面内、跨面与各轨道内部的二十八条边，写出一次、二次矩和。再由两条同面同侧边的上界平方消去四次交叉项，得每一面的纬度约束。前两式允许任意符号的高度，末式采用第二高度为负的写法。两高度相等或上界取等时不能使用严格不等号。
def M701 : Prop :=
  (∀ a b c d : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 → |d| ≤ 1 →
    let X := fourHeights a b c d
    let U := a^2+b^2
    let V := c^2+d^2
    moment X 1 + 4 = 2*(a+b+c+d)^2 ∧
    moment X 2 = 20/3 + 3*(U+V-4/3)^2 + (U-V)^2) ∧
  (∀ u v q : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 < q → q ≤ 2/5 →
    rimRadius u * rimRadius v - u*v ≤ q →
    1-q+q/(1+q)*(u-v)^2 ≤ u^2+v^2)

-- TASK M702 | 四个二点轨道的符号和排序 | 10.1.1–10.1.2 | M410,M437,M466 | 普通 | 从完整群和轨道分拆把两对点分别放入每一面。先用前三大内积均值不等式排除同面高度同号，再用无对跖点排除高度或净高度为零。若两面净高度同号，翻转整面，分离奇偶次幂后严格降能。允许交换两面并同时反转轴，从而取得下列有序代表。这里用的是全局比较，不能带入任意驻点的论证。
def M702 : Prop :=
  ∀ X : Points 8, Realizable X → HasType X C2v [2,2,2,2] →
    ∃ a b c d : ℝ, heightBox a b c d ∧ b < a ∧ c < d ∧ d ≤ a ∧ a ≤ 0.896 ∧
      shape X = shape (signedHeights a b c d) ∧ MaxLt X (121/200)

def heightTable : Set ℝ :=
  {1/3, 0.33, 0.325, 0.32, 0.315, 0.31, 0.305, 0.30, 0.29, 0.28, 0.27}

-- TASK M703 | 最大内积至少五分之二时的统一幂和比较 | 10.1.2，D.7 | M701 | 大数值 | 原证书位于 cert/restrictions/adaptive49.cpp，参数为 200000 40。对闭盒中具有指定幅值次序且最大内积达到阈值的点，交付同一个参照高度的低阶矩不等式与四次以上全部严格比较。高度可随构型改变，选定后不得随次数变化。边界包含最大内积等于五分之二的点，结论须覆盖无穷尾段。
def M703 : Prop :=
  ∀ a b c d : ℝ, 0 ≤ b → b ≤ a → 0 ≤ c → c ≤ d → d ≤ a → a ≤ 0.896 →
    let X := signedHeights a b c d
    MaxLe X (121/200) → (2:ℝ)/5 ≤ maxDot X →
    ∃ v ∈ heightTable,
      48*(v-1/3)^2 ≤ moment X 1 + 4 + (moment X 2 - 20/3) ∧
      ∀ k : ℕ, 4 ≤ k → shiftSum (antiprism v) k < shiftSum X k

-- TASK M704 | 四高度全局最低者的最大内积界 | 定理 10.1 | M702,M703,M121,M122,M402,M416 | 普通 | 将有序代表代入比较。先从参照构型的质心和三阶张量消失直接推出前三次不等式，把第四次以上的严格比较接到同一高度。按指数展开求和，再对正谱积分，恢复原标号和坐标系。结论保留每面两个高度的符号与净高度关系，严格界来自竞争构型，不能假设原构型是唯一最低者。
def M704 : Prop :=
  ∀ X : Points 8, Realizable X → HasType X C2v [2,2,2,2] →
    MaxLt X (2/5) ∧ ∃ a b c d : ℝ, heightBox a b c d ∧ b < a ∧ c < d ∧ d ≤ a ∧
      shape X = shape (signedHeights a b c d)

def planeForce (n : ℕ) (k u v : ℝ) : ℝ :=
  let r := rimRadius u
  let s := rimRadius v
  let A := (u-k)/r
  let B := (v+k)/s
  u*(u-k)*(2*u^2)^n + v*(v+k)*(2*v^2)^n -
    (u*s+v*r)*(A+B)*(1+r*s-u*v)^n/2 + (u*s-v*r)*(A-B)*(1-r*s-u*v)^n/2

-- TASK M705 | 单面函数的偏导数严格为正 | 引理 10.3，10.1.3 | - | 普通 | 固定平移参数后分别对大、小幅值求偏导。先写纬度角和、差的微分，二次时清除正分母并核对剩余多项式，再从三次开始按正文的比值估计统一处理。cert/lean/Plane.lean 可复用二次代换及系数验证。交付两个偏导的严格正号，包含相等幅值与零平移，勿把平移参数也参与求导。
def M705 : Prop :=
  ∀ (n : ℕ) (k u v : ℝ), 2 ≤ n → 0 < v → v ≤ u → u ≤ Real.sqrt (7/10) →
    rimRadius u * rimRadius v - u*v ≤ 2/5 → 0 ≤ k → k ≤ 2*u/5 →
    0 < deriv (fun x => planeForce n k x v) u ∧
    0 < deriv (fun x => planeForce n k u x) v

-- TASK M706 | 反向改变两纬度的驻点排除 | 10.1.3，角度变分 | M701,M202,M201 | 普通 | 净高度同向或两个幅值差同时指向第一面的情形，选用两面共用的纬度速度。把力减去在负一处的常数，分别估计内部边、同面跨轨道边和跨面边。利用凸割线斜率和正锐角和的界得到余项非负，再用一次矩导数给出严格性。只在起点约束最大内积，变分曲线不需要一直满足该上界。
def M706 : Prop :=
  ∀ (f : ℝ → ℝ) (a b c d : ℝ), Spectrum f → heightBox a b c d →
    MaxLe (signedHeights a b c d) (2/5) → 0 < a-b+c-d →
    ((b ≤ a ∧ d ≤ c) ∨ (b ≤ a ∧ c ≤ d ∧ d ≤ a ∧ b ≤ c)) →
    ¬ fourStationary f a b c d

-- TASK M707 | 反比例放缩及共同平移 | 10.1.3，式 (10.2)–(10.3) | M701,M705,M401 | 普通 | 处理较小幅值次序反转的剩余情形。按照两个幅值差决定是否叠加轴向平移，直接用两阶矩证明常数力贡献非负且一次力贡献严格为正。跨面高次项按大小配对，面内高次项用引理 10.3 在线段上积分。检查整段满足平移参数的约束，允许两面净高度都为零以及较大幅值相等。
def M707 : Prop :=
  ∀ (f : ℝ → ℝ) (a b c d : ℝ), Spectrum f → heightBox a b c d →
    MaxLe (signedHeights a b c d) (2/5) → b ≤ a → c ≤ d → d ≤ a → c < b →
    ¬ fourStationary f a b c d

-- TASK M708 | 任意正谱的四高度自由驻点 | 定理 10.2，10.1.3 | M706,M707 | 普通 | 在满足内积上界的四高度构型中，每面先由同侧内积确定正负，再通过换面和反转竖轴归入两种速度检验。检验用全部四个高度的自由偏导数，不能附加中心化条件或用整面翻转降能。把未被排除的等式恢复到原标号，验证四分之一转动并反射竖坐标保持点集，给出额外对称。
def M708 : Prop :=
  ∀ (f : ℝ → ℝ) (a b c d : ℝ), Spectrum f → heightBox a b c d →
    MaxLe (signedHeights a b c d) (2/5) → fourStationary f a b c d →
    a = d ∧ b = c ∧ Preserves (signedHeights a b c d) (turn (Real.pi/2) 1 (-1))

-- TASK M709 | 排除完整群恰为双镜面且含四个二点轨道 | 定理 10.2 的推论，11.1 | M704,M708,M126 | 普通 | 把全局最低者的四个高度放到自由驻点定理的范围，并由可微全局极小取得四个偏导同时消失。额外变换交换两个镜面且阶为四，而指定的完整群中每个元素平方均为恒等。将矛盾沿正交变换和重标号传回原构型。此结论仍允许更大的完整群含有该四轨道子群，也保留另一种轨道分拆。
def M709 : Prop := Sphere.NoFourPairs


/- 七点，一个固定点。坐标顺序为固定点、零号对、正号对、负号对。 -/
def mirrorNormal := xyz 0 0 1
def pairPoint (x y : ℝ) : E := xyz x y (Real.sqrt (1 - x^2 - y^2))
def pairBack (x y : ℝ) : E := xyz x y (-Real.sqrt (1 - x^2 - y^2))
def oneFixed (a b m h k d : ℝ) : Points 7 :=
  ![xyz 1 0 0, pairPoint (-a) h, pairBack (-a) h,
    pairPoint (b+d) (m-k), pairBack (b+d) (m-k),
    pairPoint (b-d) (-m-k), pairBack (b-d) (-m-k)]

def pairedCritical (f : ℝ → ℝ) (X : Points 7) : Prop :=
  ∃ σ, Paired X mirrorNormal σ ∧ PairedStationary f X mirrorNormal σ

def sortedSeven (a b m h k d : ℝ) : Prop :=
  Configuration (oneFixed a b m h k d) ∧ 0 ≤ h ∧ 0 ≤ m-k ∧ 0 ≤ m+k ∧
  ∃ η x y l p q : ℝ, η ∈ Set.Icc 0 1 ∧ x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧
    x+η ≤ 1 ∧ η ≤ y ∧ l ∈ Set.Icc 0 1 ∧ p ∈ Set.Icc 0 1 ∧ q ∈ Set.Icc 0 1 ∧
    -a = l*Real.cos (Real.pi*(1-η)) ∧ h = l*Real.sin (Real.pi*(1-η)) ∧
    b+d = p*Real.cos (Real.pi*x) ∧ m-k = p*Real.sin (Real.pi*x) ∧
    b-d = q*Real.cos (Real.pi*(2-y)) ∧ -m-k = q*Real.sin (Real.pi*(2-y))

def sevenOtherEdges (X : Points 7) (t : ℝ) : Prop :=
  ∀ i j : Fin 7, i < j → (i,j) ≠ (1,2) → ⟪X i,X j⟫ ≤ t

def sevenRegion (a b m h k d bMax : ℝ) : Prop :=
  let X := oneFixed a b m h k d
  Configuration X ∧
  ((⟪X 1,X 2⟫ ≤ 0.30 ∧ sevenOtherEdges X 0.30 ∧ 0.62 ≤ a ∧ 0 ≤ b ∧
      0.55 ≤ m ∧ h ∈ Set.Icc 0 0.26 ∧ |k| ≤ 0.20 ∧ |d| ≤ 0.20) ∨
   (⟪X 1,X 2⟫ ≤ 0.52 ∧ sevenOtherEdges X 0.42 ∧ a ∈ Set.Icc 0.70 0.87 ∧
      b ∈ Set.Icc 0.07 bMax ∧ m ∈ Set.Icc 0.62 0.80 ∧
      h ∈ Set.Icc 0 0.16 ∧ |k| ≤ 0.12 ∧ |d| ≤ 0.12))

-- TASK M710 | 保持指定配对的七点镜面坐标 | 10.2.1–10.2.2 | - | 普通 | 把原镜面法向送到第三轴、固定点送到第一轴。沿统一的切向变分，用驻定和力严格为正排除投影方向全在开半圆中，排序并按需反向得到角度范围。处理法向高度为一的投影方向任意性及共线边界。给出正交变换和置换的具体对应，证明变换后所有保持配对的可微曲线仍满足驻定性。
def M710 : Prop :=
  ∀ (f : ℝ → ℝ) (X : Points 7) (u : E) σ, ShiftSeries f → Configuration X →
    Mirror X u → (fixed X u).ncard = 1 → Paired X u σ → PairedStationary f X u σ →
    ∃ (Q : O) (τ : Equiv.Perm (Fin 7)) (a b m h k d : ℝ),
      Q u = mirrorNormal ∧ (∀ i, Q (X (τ i)) = oneFixed a b m h k d i) ∧
      sortedSeven a b m h k d ∧ pairedCritical f (oneFixed a b m h k d)

-- TASK M711 | 固定点的角向平衡和凸割线界 | 10.2.2，式 (10.10) | - | 普通 | 在镜面内单独转动固定点，将六条相邻边两两合并。移位级数逐项求导在负一端点须取右导数，展开式不限制势在负一左侧的取值。对正负号投影横坐标之间的割线应用凸性，推出含等号的必要条件。保留等号是为了在混合二阶矩严格为正时推出二倍偏差严格大于另一偏差。
def M711 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f →
    Configuration (oneFixed a b m h k d) → pairedCritical f (oneFixed a b m h k d) →
    let g := derivWithin f (Set.Ici (-1))
    h*g (-a) + (m-k)*g (b+d) - (m+k)*g (b-d) = 0 ∧
    (0 < d → 0 ≤ k → 2*k ≤ h → -a ≤ b-d → m*d ≤ k*(a+b)) ∧
    (h = 0 → k = 0 → 0 < m → d = 0)

-- TASK M712 | 能量比较和角向平衡限制到两个域 | 引理 10.5，10.2.3 | M320,M711,M430,M432 | 大数值 | 原证书位于 cert/mirror/seven/global.cpp 与 constants.py。交付从指定镜面内驻定及不超过参照构型能量推出的两列闭域析取。零号边按下标单独记，另二十条保留全部重数。第二列的横坐标上限是百分之二十八。结论只依赖移位级数系数条件和两项必要条件，不能添加自由全局极小性。
def M712 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sortedSeven a b m h k d →
    pairedCritical f (oneFixed a b m h k d) →
    Energy (dot f) (oneFixed a b m h k d) ≤ Energy (dot f) reference7 →
    sevenRegion a b m h k d 0.28

-- TASK M713 | 两域内投影偏差的符号 | 引理 10.6，10.2.5 | M711 | 普通 | 仅在引理 10.5 留下的两个闭域中运用角向平衡。先反设横向偏差为负，按另一偏差的符号分别交换高度增量或转动投影，用只缩小纵坐标的变分处理余下情况。回到固定点的平衡式推出两偏差都非负。该解析论证不调用旧的宽域符号搜索，零偏差和各域的端点必须允许。
def M713 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f →
    sevenRegion a b m h k d 0.28 → pairedCritical f (oneFixed a b m h k d) →
    0 ≤ d ∧ 0 ≤ k

-- TASK M714 | 非正混合二阶矩的驻点排除 | 引理 10.7，10.2.6 | M711 | 大数值 | 原证书位于 cert/mirror/seven_a/main.cpp 和 seven_a/proof.tree，另有 cert/lean/VerifiedSeven.lean 的单对变分。交付两域内非负偏差、偏差和严格为正、混合二阶矩非正时的非驻定性。覆盖必须包含混合矩为零及任意接近对称点的情形，不得预先给偏差和加正下界，也不要求能量比较。
def M714 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sevenRegion a b m h k d 0.28 →
    0 ≤ d → 0 ≤ k → 0 < h+k → 2*m*d-a*h-2*b*k ≤ 0 →
    ¬ pairedCritical f (oneFixed a b m h k d)

-- TASK M715 | 正混合二阶矩的严格变分 | 引理 10.8，10.2.7 | - | 大数值 | 原证书位于 cert/mirror/seven_b/v.cpp。交付每个给定构型与其镜面对合下的一条可微曲线，保持点互异、单位长度和该对合，能量导数严格为正。第二列横坐标上限放宽到百分之三十。只处理严格正的混合矩，偏差允许任意接近零，所选曲线须同时作用于同一势的全部项。
def M715 : Prop :=
  ∀ (f : ℝ → ℝ) (a b m h k d : ℝ), ShiftSeries f → sevenRegion a b m h k d 0.30 →
    0 < d → h < 2*k → 0 < 2*m*d-a*h-2*b*k →
    let X := oneFixed a b m h k d
    ∀ σ, Paired X mirrorNormal σ →
    ∃ (γ : ℝ → Points 7) (r : ℝ), γ 0 = X ∧ DifferentiableAt ℝ γ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), Configuration (γ t) ∧ Paired (γ t) mirrorNormal σ) ∧
      0 < r ∧ HasDerivAt (fun t => Energy (dot f) (γ t)) r 0

-- TASK M716 | 七点受限驻定下的垂直镜面 | 10.2.8，9.5.1 | M710,M711,M712,M713,M714,M715 | 普通 | 先固定法向与标号配对，应用两域限制及偏差符号。若偏差和正，混合矩非正时直接矛盾，正时由割线界得二倍偏差的严格条件并应用另一变分。余下两个偏差为零，固定点角平衡迫使第三个也为零。反转第二坐标再共轭回原坐标系。保留受限假设，以供显式双指数势使用。
def M716 : Prop := Sphere.PairedMirrorLemma

-- TASK M717 | 一固定点镜面的移位级数定理 | 定理 10.4 | M716,M320 | 普通 | 从保持点集的反射诱导唯一置换，并在固定该置换的曲线中取双侧导数。以负一处的右侧解析展开处理对跖点，证明能量沿曲线可微，极小性使导数为零。验证参照七点构型合法，再用弱能量比较调用受限引理。高次系数允许为零，尤其不能用正谱表示替代给定级数假设。
def M717 : Prop := Sphere.Theorem104

-- TASK M718 | 七点完全单调势的指定镜面结论 | 定理 1.2 第一项，10.2 | M717,M401 | 普通 | 从平方弦长势转为内积势，确认不同构型之间因常数项增加的能量相同。用正谱表示得到移位幂展开及前三个系数严格正。逐一代入任意给定的最低者及恰固定一点的镜面，把垂直镜面结论传回弦长势。保留对原镜面的全称量词，不要求最低者唯一或完整群恰为单镜面群。
def M718 : Prop := Sphere.Mirror71


/- 八点镜面的公共条件。保持指定反射的速度可逐点归一化为同一配对内的曲线。 -/
def mirrorCritical8 (f : ℝ → ℝ) (X : Points 8) : Prop :=
  ∀ v : Points 8, Tangent X v →
    (∀ i j, reflection mirrorNormal (X i) = X j → reflection mirrorNormal (v i) = v j) →
    firstVar f X v = 0

def topEdgeLimits (X : Points 8) : Prop :=
  MaxLt X 0.53 ∧
  ∀ F : Finset (Fin 8 × Fin 8), (∀ e ∈ F, e.1 < e.2) →
    (F.card = 2 → (∑ e ∈ F, ⟪X e.1,X e.2⟫) < 2*0.485) ∧
    (F.card = 3 → (∑ e ∈ F, ⟪X e.1,X e.2⟫) < 3*0.465)

def innerHeight (X : Points 8) : ℝ :=
  1/3 - Real.sqrt ((‖∑ i, X i‖^2 + frameError X)/96)

def compareFromFive (X : Points 8) : Prop :=
  ∃ l : ℝ, 0.265 ≤ l ∧ l ≤ 0.325 ∧ ∀ n : ℕ, 5 ≤ n →
    shiftSum (antiprism (max l (innerHeight X))) n ≤ shiftSum X n

def otherFour (X : Points 8) (u : E) : Prop :=
  ∃ v, Perpendicular X u v ∧ fixed X v = Set.range X \ fixed X u

def otherTwo (X : Points 8) (u : E) : Prop :=
  ∃ v, Perpendicular X u v ∧ (fixed X v).ncard = 2 ∧ Disjoint (fixed X u) (fixed X v)

-- TASK M719 | 八点反证假设下的通用必要条件 | 10.3.1，10.4.1，5.7–5.8 | M126,M415,M426,M211 | 普通 | 两类八点镜面都需要同一组大内积界和指定镜面内的驻点条件。把坐标轴固定以后，将总能量的驻定限制到按镜面配对的速度。若存在同一个合法高度控制所有五次以上的幂和，引理 5.8 给出前四次并在第四次严格。分别对四点和两点的反证假设应用，保留对所有可选高度的限制。
def M719 : Prop :=
  ∀ (f : ℝ → ℝ) (X : Points 8), Spectrum f → Minimum (dot f) X →
    Mirror X mirrorNormal →
    (((fixed X mirrorNormal).ncard = 4 ∧ ¬ otherFour X mirrorNormal) ∨
     ((fixed X mirrorNormal).ncard = 2 ∧ ¬ otherTwo X mirrorNormal)) →
    topEdgeLimits X ∧ mirrorCritical8 f X ∧ ¬ compareFromFive X

def fourFixed (a b u v x y z : ℝ) : Points 8 :=
  ![xyz a 0 (rimRadius a), xyz a 0 (-rimRadius a),
    turn z 1 1 (xyz (-b) 0 (rimRadius b)), turn z 1 1 (xyz (-b) 0 (-rimRadius b)),
    turn x 1 1 (xyz u (rimRadius u) 0), turn x 1 1 (xyz u (-rimRadius u) 0),
    turn y 1 1 (xyz (-v) (rimRadius v) 0), turn y 1 1 (xyz (-v) (-rimRadius v) 0)]

def fourAngles (a b u v x y z : ℝ) : Prop :=
  ∃ l m p q : ℝ, let θ : ℝ := 1036/1024
    θ/2 ≤ l ∧ l ≤ m ∧ m ≤ Real.pi/2 ∧ p ∈ Set.Icc (θ/2) (Real.pi-3*θ/2) ∧
    q ∈ Set.Icc (θ/2) (Real.pi-3*θ/2) ∧ p+q+|y-x| ≤ Real.pi-θ ∧
    0 ≤ x ∧ x ≤ p ∧ |z-y| ≤ Real.pi ∧
    a = Real.cos l ∧ b = Real.cos m ∧ u = Real.cos p ∧ v = Real.cos q

def fourSmall (a b u v x y z : ℝ) : Prop :=
  let d := a-b
  let H := u*Real.cos x - v*Real.cos y + a - b*Real.cos z
  0 < d ∧ d ≤ 0.10 ∧ |a^2+b^2-2/3| ≤ 0.9*d^2 ∧
  0.6*d^2 ≤ a^2+b^2+2*u^2+2*v^2-2 ∧
  ∀ t ∈ ({u-b,v-a,H,Real.sin x,Real.sin y,Real.sin z} : Set ℝ), |t| ≤ 0.5*d^2

def fourMiddle (a b u v x y z : ℝ) : Prop :=
  let d := a-b
  let H := u*Real.cos x - v*Real.cos y + a - b*Real.cos z
  0.10 ≤ d ∧ d ≤ 0.40 ∧
  a^2+b^2-2/3 ∈ Set.Icc (0.25*d^2) (0.75*d^2) ∧
  u^2+v^2-2/3 ∈ Set.Icc (0.25*d^2) (0.75*d^2) ∧
  |u-b| ≤ 0.20*d^2 ∧ |v-a| ≤ 0.20*d^2 ∧ |Real.sin x| ≤ 0.20*d^2 ∧
  |Real.sin (x-y)| ≤ 0.20*d^2 ∧ |H| ≤ 0.25*d^2 ∧ |Real.sin y| ≤ 0.25*d^2 ∧
  |Real.sin z| ≤ 0.44*d^2 ∧ |Real.sin (y-z)| ≤ 0.44*d^2

def fourLarge (a b u v x y z : ℝ) : Prop :=
  a ∈ Set.Icc 0.746 0.817 ∧ v ∈ Set.Icc 0.746 0.817 ∧
  b ∈ Set.Icc 0.312 0.425 ∧ u ∈ Set.Icc 0.312 0.425 ∧
  a^2+b^2 ∈ Set.Icc 0.70 0.79 ∧ u^2+v^2 ∈ Set.Icc 0.70 0.79 ∧
  |u-b| ≤ 0.035 ∧ |v-a| ≤ 0.035 ∧ |a-v+u-b| ≤ 0.045 ∧
  |Real.sin x| ≤ 0.035 ∧ |Real.sin y| ≤ 0.055 ∧ |Real.sin z| ≤ 0.130 ∧
  |Real.sin (x-y)| ≤ 0.025 ∧ |Real.sin (y-z)| ≤ 0.110

def fourCriticalRegion (a b u v x y z : ℝ) : Prop :=
  0 < b ∧ b < a ∧ a < 1 ∧ 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
  |x| < Real.pi/2 ∧ |y| < Real.pi/2 ∧ |z| < Real.pi/2 ∧
  (fourSmall a b u v x y z ∨ fourMiddle a b u v x y z ∨ fourLarge a b u v x y z)

def cubeNeighborhood (a b u v x y z : ℝ) : Prop :=
  b ≤ a ∧ |x| ≤ 0.028 ∧ |y| ≤ 0.028 ∧ |z| ≤ 0.028 ∧
  ∀ t ∈ ({a,b,u,v} : Set ℝ), |t-1/Real.sqrt 3| ≤ 0.028

-- TASK M720 | 四固定点的七个角参数 | 10.3.1，式 (1) | M415 | 普通 | 以较大的投影半径为第一轴，选包含该轴的固定点间隙和对面间隙，按需改变镜面定向。从各固定点和镜像对的内部夹角推得闭盒限制。较小投影为零时允许任取方向，固定点间隙超过半圆也要保留，故不预设两组半间隙的余弦为正。交付把原镜面法向送至第三轴的正交变换和对应标号。
def M720 : Prop :=
  ∀ (X : Points 8) (w : E), Configuration X → MaxLt X 0.53 → Mirror X w →
    (fixed X w).ncard = 4 →
    ∃ (Q : O) (σ : Equiv.Perm (Fin 8)) (a b u v x y z : ℝ), Q w = mirrorNormal ∧
      (∀ i, Q (X (σ i)) = fourFixed a b u v x y z i) ∧ fourAngles a b u v x y z

-- TASK M721 | 四固定点三个区域上的驻点定理 | 引理 10.10，10.3.2 | M202,M401,M201 | 大数值 | 原证书位于 cert/mirror/cube/check.cpp。对三组半径、角度和矩限制的并集，交付仅由镜面内驻定推出三角为零的结论。第一组允许正半径差任意接近零，第二、三组中两个平方和都需满足各自的双侧限制。保留角度主值条件，不额外假设最大内积、质心或二设计条件。
def M721 : Prop :=
  ∀ (f : ℝ → ℝ) (a b u v x y z : ℝ), Spectrum f →
    fourCriticalRegion a b u v x y z →
    Configuration (fourFixed a b u v x y z) →
    mirrorCritical8 f (fourFixed a b u v x y z) → x = 0 ∧ y = 0 ∧ z = 0

-- TASK M722 | 立方体附近十二条边的高次比较 | 引理 10.11，10.3.3 | - | 普通 | 从十二条在立方体达到最大内积的边出发，比较初始权重的均值和所需高度。按半径差和角差转移五十分之一的权重。除第一驻点区域外，利用三次 Hölder 不等式推出从六十四次开始的一致严格比较。包括两投影半径相等的退化处，整个论证采用解析不等式，不依赖旧权重证书。
def M722 : Prop :=
  ∀ a b u v x y z : ℝ, cubeNeighborhood a b u v x y z →
    let X := fourFixed a b u v x y z
    fourSmall a b u v x y z ∨
    ∀ (n : ℕ) (h : ℝ), 64 ≤ n → 0.282 ≤ h → h ≤ max 0.282 (innerHeight X) →
      shiftSum (antiprism h) n < shiftSum X n

-- TASK M723 | 四固定点根域的完整覆盖 | 10.3.4，D.8.1 | M428,M429,M430,M431,M432 | 大数值 | 原证书位于 cert/mirror/four/global.cpp、global.tree 和 bounds.py。给出满足角域和前三条边界的构型所落入的三个结论。最后一项须同时交付立方体邻域和第五至第六十三次对指定同一高度的比较，留待高次引理接续。不得只输出盒数、叶数或程序成功标记。
def M723 : Prop :=
  ∀ a b u v x y z : ℝ, fourAngles a b u v x y z →
    let X := fourFixed a b u v x y z
    Configuration X → topEdgeLimits X →
    fourCriticalRegion a b u v x y z ∨ compareFromFive X ∨
      (cubeNeighborhood a b u v x y z ∧
       ∀ n : ℕ, 5 ≤ n → n < 64 → shiftSum (antiprism (max 0.282 (innerHeight X))) n ≤ shiftSum X n)

-- TASK M724 | 四固定点产生互补的垂直镜面 | 定理 10.9，10.3.4 | M719,M720,M721,M722,M723 | 普通 | 将任意给定反射变为标准坐标下的镜面，保存无互补垂直镜面的反证假设。对全域覆盖三种结果分别调用驻点判据、幂和比较或立方体邻域引理。进入驻点区域时核对三个角为零恰使两对镜像点全在第二镜面内，其余各点均被移动。最后用原坐标变换的逆变换恢复单位法向。
def M724 : Prop :=
  ∀ (X : Points 8) (w : E), Realizable X → Mirror X w → (fixed X w).ncard = 4 →
    otherFour X w

-- TASK M725 | 互补固定点的子群轨道 | 定理 10.9，定理 1.2 第二项 | - | 普通 | 先对任意一对具有互补固定点集的垂直镜面，用两法向正交证明反射交换。逐点证明恰有一个反射固定该点，另一反射将它送到同属原固定集合的另一点，得到四个二点轨道。本题对任意构型给出逐点交换性质，供下一题对指定镜面选取见证时使用，完整群可以严格更大。
def M725 : Prop :=
  ∀ (X : Points 8) (u v : E), Configuration X → Mirror X u → Perpendicular X u v →
    fixed X v = Set.range X \ fixed X u →
    OrbitSizes X {id, reflection u, reflection v, reflection u ∘ reflection v} [2,2,2,2] ∧
    ∀ x ∈ fixed X u, reflection v x ∈ fixed X u ∧ reflection v x ≠ x ∧
      reflection v (reflection v x) = x

-- TASK M726 | 八点四固定点的公开题面 | 定理 1.2 第二项，11.1 | M724,M725 | 普通 | 对任意允许的完全单调势及其给定的最低者使用互补镜面存在性。取出第二个单位法向量，将两镜面的固定集合代入轨道结论，并逐项投影出题面要求的固定点互换关系与反射平方恒等。确保单位法向、垂直和指定镜面均保留，不要把原来的四个固定点替换为事后选择的一组点。
def M726 : Prop := Sphere.Mirror84


/- 两个固定点。最初的角度参数允许同向的投影。 -/
def adjacentFixed (X : Points 8) : Prop :=
  ∃ (a : Fin 5 → ℝ) (z : Fin 3 → ℝ),
    (∀ i, 0 < z i ∧ z i ≤ 1) ∧
    (∀ i : Fin 4, a i.succ - a i.castSucc ∈ Set.Icc 0 Real.pi) ∧
    a 0 + 2*Real.pi - a 4 ∈ Set.Icc 0 Real.pi ∧
    X = ![polar 0 (a 0), polar 0 (a 1), polar (z 0) (a 2), polar (-z 0) (a 2),
          polar (z 1) (a 3), polar (-z 1) (a 3), polar (z 2) (a 4), polar (-z 2) (a 4)]

def separatedFixed (X : Points 8) : Prop :=
  ∃ α l p q x y z : ℝ, let θ : ℝ := 1034/1024
    α ∈ Set.Icc (θ/2) (Real.pi-θ/2) ∧ l ∈ Set.Icc (θ/2) (Real.pi/2) ∧
    p ∈ Set.Icc (θ/2) (Real.pi/2) ∧ q ∈ Set.Icc (θ/2) (Real.pi/2) ∧
    0 ≤ x ∧ x ≤ min α (Real.pi-α) ∧ α ≤ y ∧ α ≤ z ∧
    Real.pi ≤ y+z ∧ y+z ≤ 2*Real.pi ∧ max y z ≤ Real.pi+α ∧
    X = ![polar 0 α, polar 0 (-α), polar (Real.sin l) x, polar (-Real.sin l) x,
          polar (Real.sin p) y, polar (-Real.sin p) y,
          polar (Real.sin q) (-z), polar (-Real.sin q) (-z)]

def twoFixed (c a b m h k d : ℝ) : Points 8 :=
  ![xyz c (rimRadius c) 0, xyz c (-rimRadius c) 0,
    pairPoint a h, pairBack a h, pairPoint (-b+d) (m-k), pairBack (-b+d) (m-k),
    pairPoint (-b-d) (-m-k), pairBack (-b-d) (-m-k)]

def twoNarrow (c a b m h k d : ℝ) : Prop :=
  MaxLt (twoFixed c a b m h k d) 0.370 ∧ 0.466 < b ∧ b < 0.614 ∧
  0 ≤ h ∧ h < 0.03 ∧ |d| < 0.03 ∧ |k| < 0.03 ∧ |b-c| < 0.08 ∧ |b-a| < 0.08 ∧
  |c+a-2*b| < 0.05 ∧ |m-Real.sqrt ((1-b^2)/2)| < 0.035

def twoMid (c a b m h k d : ℝ) : Prop :=
  let x := (c-a)/2
  let y := (c+a)/2-b
  let z := m-Real.sqrt ((1-b^2)/2)
  let Z := b*d+m*k
  (b ∈ Set.Icc 0.506 0.538 ∧ |x| ≤ 0.022 ∧ |y| ≤ 0.025 ∧ |z| ≤ 0.005 ∧
    |h| ≤ 0.010 ∧ |k| ≤ 0.017 ∧ |d| ≤ 0.030 ∧ |Z| ≤ 0.004) ∨
  (b ∈ Set.Icc 0.500 0.564 ∧ |x| ≤ 0.080 ∧ |y| ≤ 0.016 ∧ |z| ≤ 0.010 ∧
    |h| ≤ 0.020 ∧ |k| ≤ 0.030 ∧ |d| ≤ 0.030 ∧ |Z| ≤ 0.008)

def twoHigh (c a b m h k d : ℝ) : Prop :=
  b ∈ Set.Icc 0.563 0.614 ∧ |(c-a)/2| ≤ 0.030 ∧ |(c+a)/2-b| ≤ 0.020 ∧
  |m-Real.sqrt ((1-b^2)/2)| ≤ 0.020 ∧ |h| ≤ 0.020 ∧ |d| ≤ 0.020 ∧ |k| ≤ 0.020

-- TASK M727 | 固定点的两种圆周次序 | 10.4.1–10.4.2 | M411,M415 | 普通 | 用前三大内积均值排除投影为零，再由球心在凸包内部得到相邻投影间隙小于半圆。将两个固定点和三个镜像对按圆周读出，允许方向并列，模去循环和反向后只有两种次序。分居两个间隙时对齐短标号弧的中点并选定方向，给出七个角参数的共同约束及正交重标号等式。
def M727 : Prop :=
  ∀ (X : Points 8) (w : E), Realizable X → Mirror X w → (fixed X w).ncard = 2 →
    ∃ (Q : O) (σ : Equiv.Perm (Fin 8)), Q w = mirrorNormal ∧
      let Y := fun i => Q (X (σ i))
      adjacentFixed Y ∨ separatedFixed Y

-- TASK M728 | 同一间隙的高次幂比较 | 引理 10.13，10.4.1 | M427 | 大数值 | 原证书位于 cert/mirror/order/compare.cpp。对两固定点相邻的圆周次序和最大内积不超过二百分之一百二十一，交付所有五次及以上的严格比较。包括零间隙及法向高度为一时任意指定的投影方向。第四次不在本题范围，低阶将改由统一高度的比较处理。
def M728 : Prop :=
  ∀ X : Points 8, Configuration X → adjacentFixed X → MaxLe X (121/200) →
    ∀ n : ℕ, 5 ≤ n → shiftSum (antiprism (1/3)) n < shiftSum X n

-- TASK M729 | 两个不同间隙中的角域覆盖 | 引理 10.14，10.4.2 | M428,M429,M430,M431,M432 | 大数值 | 原证书位于 cert/mirror/angles/narrow.cpp、narrow.tree 和 constants.py。对已有圆周次序且满足大内积均值界的点，交付从五次起同一参照高度的比较，或原标号下的精确直角坐标及引理所列全部严格界。横向偏差的零端点须保留，坐标中的法向分量取正平方根并与负号点配对。
def M729 : Prop :=
  ∀ X : Points 8, Configuration X → separatedFixed X → topEdgeLimits X →
    compareFromFive X ∨
    ∃ c a b m h k d : ℝ, X = twoFixed c a b m h k d ∧ twoNarrow c a b m h k d

-- TASK M730 | 直角坐标下的三个闭区域 | 引理 10.15，10.4.3 | M428,M429,M430,M431 | 大数值 | 原证书位于 cert/mirror/regions/cover.cpp 和 cover.tree。假设前一步的直角坐标界且最大内积严格超过百分之二十八，交付高次比较或三个闭域之一。不得在结论中改变标号，前两域保留投影差组合的限制，第三域只保留表中列明的分量界。各区域重叠或相接的端点均包含在内。
def M730 : Prop :=
  ∀ c a b m h k d : ℝ, let X := twoFixed c a b m h k d
    Configuration X → twoNarrow c a b m h k d → 0.280 < maxDot X →
    compareFromFive X ∨ twoMid c a b m h k d ∨ twoHigh c a b m h k d

def twoLow (c a b m h k d : ℝ) : Prop :=
  c ∈ Set.Icc (7/16) (5/8) ∧ a ∈ Set.Icc (7/16) (5/8) ∧
  b ∈ Set.Icc 0.46 0.54 ∧ m ∈ Set.Icc 0.5771875 0.6571875 ∧
  |h| ≤ 0.03 ∧ |k| ≤ 0.03 ∧ |d| ≤ 0.03

-- TASK M731 | 低端坐标范围的解析收紧 | 10.4.4，式 (2)–(4) | - | 普通 | 为使低端驻点检验适用，从较宽的坐标限制和最大内积界开始。用两侧法向高度的下界与同侧点之间的内积消去纵向平方项，先控制平均投影，再约束高度半差。用其余两条边排除固定点和中间对横坐标过小的情况。所有边界按弱不等式处理，尤其把最大内积恰为百分之二十八留在本支。
def M731 : Prop :=
  ∀ c a b m h k d : ℝ, Configuration (twoFixed c a b m h k d) →
    MaxLe (twoFixed c a b m h k d) 0.280 →
    b ∈ Set.Icc 0.466 0.614 → |c-b| ≤ 0.08 → |a-b| ≤ 0.08 →
    |m-Real.sqrt ((1-b^2)/2)| ≤ 0.08 → |h| ≤ 0.03 → |k| ≤ 0.03 → |d| ≤ 0.03 →
    twoLow c a b m h k d

-- TASK M732 | 低端的镜面驻点 | 引理 10.16 第一项，10.4.4 | M202,M401,M201 | 大数值 | 原证书位于 cert/mirror/stationary/check.cpp、check.tree 和 variation.hpp。交付在低端闭域和最大内积上界内，保持指定镜面的任意驻点具有三个零偏差。法向高度只由球面方程和相应符号确定，两组横坐标不必排序，不能附加中心化或全局比较条件，亦不能舍去零偏差附近的点。
def M732 : Prop :=
  ∀ (f : ℝ → ℝ) (c a b m h k d : ℝ), let X := twoFixed c a b m h k d
    Spectrum f → Configuration X → twoLow c a b m h k d → MaxLe X 0.280 →
    mirrorCritical8 f X → h = 0 ∧ k = 0 ∧ d = 0

-- TASK M733 | 区域一、二的镜面驻点 | 引理 10.16 第二项，10.4.4 | M202,M401,M201 | 大数值 | 原证书位于 cert/mirror/regions/force.cpp、force.tree 及 cert/mirror/stationary/variation.hpp。对于处在中间内积范围、满足直角坐标限制并位于前两个闭域并集中的构型，交付镜面驻点的三个偏差为零。保留弱边界及两域交集，不要求质心为零或已知完整点群。
def M733 : Prop :=
  ∀ (f : ℝ → ℝ) (c a b m h k d : ℝ), let X := twoFixed c a b m h k d
    Spectrum f → Configuration X → twoNarrow c a b m h k d → 0.280 < maxDot X →
    twoMid c a b m h k d → mirrorCritical8 f X → h = 0 ∧ k = 0 ∧ d = 0

-- TASK M734 | 区域三的统一高度比较 | 引理 10.17，10.4.5 | M416,M423,M426,M428 | 普通 | 把二十八条边按反棱柱极限的四类重数合并，利用均值和组内方差估计高度调整带来的代价。按正文逐阶处理五、六、七次并用递增性延至全部高次，前四次用共同高度判据，在第四次取得严格性。给定镜面缺少恰固定另两点的垂直镜面是严格性的必要反证条件，结论必须有同一实际竞争构型。
def M734 : Prop :=
  ∀ c a b m h k d : ℝ, let X := twoFixed c a b m h k d
    Configuration X → twoHigh c a b m h k d → MaxLe X 0.370 →
    ¬ otherTwo X mirrorNormal →
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧
      (∀ n : ℕ, 1 ≤ n → shiftSum (antiprism v) n ≤ shiftSum X n) ∧
      shiftSum (antiprism v) 4 < shiftSum X 4

-- TASK M735 | 两固定点强制出现另一个镜面 | 10.4.6，定理 10.12 | M719,M727,M728,M729,M730,M731,M732,M733,M734,M402,M428 | 普通 | 相邻次序先用高度单调性把高次比较转到合法参照。另一种次序应用角域覆盖和三域结论，低端与前两域的驻点具有零偏差，故反转第二坐标交换固定点而逐点固定中间一对。区域三则直接由全次数比较矛盾。把镜面送回原坐标，保留固定两个新点且与原固定集不相交的性质。
def M735 : Prop :=
  ∀ (X : Points 8) (u : E), Realizable X → Mirror X u → (fixed X u).ncard = 2 →
    otherTwo X u

-- TASK M736 | 两个垂直镜面的轨道和公开结论 | 定理 10.12，定理 1.2 第三项 | M735 | 普通 | 对任意最低者和指定镜面取上一题给出的垂直镜面。由正交法向直接算出两反射交换且乘积为半转。每组固定点在另一反射下成一个二点轨道，剩余点若被乘积固定就同时属于两个镜面，与两固定集不交矛盾。因此四个剩余点组成单个四点轨道。只断言所生成子群的轨道分拆。
def M736 : Prop := Sphere.Mirror82

end Sphere.Tasks
