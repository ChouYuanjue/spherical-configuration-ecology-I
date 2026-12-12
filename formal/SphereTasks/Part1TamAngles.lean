import SphereTasks.Part5B

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Tasks
namespace Coding

def alpha (t : ℝ) : ℝ := Real.arccos (t / (1 + t))
def beta (t : ℝ) : ℝ := 2 * Real.pi - 3 * alpha t
def rho (t : ℝ) : ℝ := Real.arccos ((t - 1) / (1 + t))

-- 在 0 < x < π 上，这一写法与 π − 2 arctan (t tan (x/2)) 相同。
def adjacentAngle (t x : ℝ) : ℝ :=
  2 * Real.arccos (t * Real.sin (x / 2) /
    Real.sqrt (Real.cos (x / 2) ^ 2 + t ^ 2 * Real.sin (x / 2) ^ 2))

def halfCot (x : ℝ) : ℝ := Real.cos (x / 2) / Real.sin (x / 2)

structure AngleFacts (t : ℝ) : Prop where
  small : t < 131 / 500
  distance : 2 * Real.pi / 5 < Real.arccos t
  range : alpha t ∈ Set.Ioo (2 * Real.pi / 5) (Real.pi / 2)
  cosine : Real.cos (alpha t) = t / (1 + t)
  betaRange : beta t ∈ Set.Ioo (alpha t) (2 * alpha t)
  maps : Set.MapsTo (adjacentAngle t) (Set.Ioo 0 Real.pi) (Set.Ioo 0 Real.pi)
  half : ∀ x y : ℝ, x ∈ Set.Ioo 0 Real.pi → y ∈ Set.Ioo 0 Real.pi →
    (halfCot x * halfCot y = t ↔ adjacentAngle t x = y)
  invol : ∀ x : ℝ, x ∈ Set.Ioo 0 Real.pi → adjacentAngle t (adjacentAngle t x) = x
  anti : StrictAntiOn (adjacentAngle t) (Set.Ioo 0 Real.pi)
  left : adjacentAngle t (alpha t) = 2 * alpha t
  right : adjacentAngle t (2 * alpha t) = alpha t

structure AngleComparison (t : ℝ) : Prop where
  rhoRange : rho t ∈ Set.Ioo 0 Real.pi
  fixed : adjacentAngle t (rho t) = rho t
  leRho : beta t ≤ rho t
  rhoEq : beta t = rho t ↔ t = codeQ
  leImage : beta t ≤ adjacentAngle t (beta t)
  imageEq : adjacentAngle t (beta t) = beta t ↔ t = codeQ
  upper : 57 / 250 < t → rho t < 3 * Real.pi / 4

def turnDet (x y z : E) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

-- 中间参数是角的顶点。只在单位球面、非退化三元组上使用。
def corner (a b c : E) : ℝ :=
  let u := a - ⟪b,a⟫ • b
  let v := c - ⟪b,c⟫ • b
  Real.arccos (⟪u,v⟫ / (‖u‖ * ‖v‖))

def cyclicPositive (X : Points 5) : Prop :=
  ∀ i j k : Fin 5, i < j → j < k → 0 < turnDet (X i) (X j) (X k)

end Coding
open Coding

-- TASK M170 | 接触角与四环相邻角的对合 | 8.1，编码补证 第 3、4 节 | - | 普通 | 先估计接触距离与最小间隙，给出半角余切乘积的精确等价，再由余切的单调性推出对合、严格递减和两个端点的像。所有等价都限制在开区间内。
def M170 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ codeQ → AngleFacts t

-- TASK M178 | 四环相邻角的不动点及取等判据 | 8.1，编码补证 第 4、7 节 | M170 | 普通 | 用不动点的余弦与剩余间隙的余弦比较，保留等号的两个方向。另在八点粗界之上给出不动点的严格上界，供三棱柱情形使用。
def M178 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ codeQ → AngleComparison t

-- TASK M171 | 相邻角函数的严格凹性与角和上界 | 8.1，编码补证 第 4 节 | M170,M178 | 普通 | 求导后比较分母，在整个开区间内证明严格凹性。将中点不等式用于一对相邻角，并用不动点及严格单调性给出角和上界。
def M171 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ codeQ →
    StrictConcaveOn ℝ (Set.Ioo 0 Real.pi) (adjacentAngle t) ∧
    ∀ x : ℝ, x ∈ Set.Ioo 0 Real.pi → x + adjacentAngle t x ≤ 2 * rho t

-- TASK M172 | 固定角和时的三条严格下界 | 8.1，编码补证 第 4 节 | M170,M178,M171 | 普通 | 将两项沿固定和的线段移至端点，再处理剩余的一对内点。区分两个角与三个角的三种总和，逐一核对最终端点的组合及严格不等号。
def M172 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ codeQ →
    let a := alpha t
    let I := Set.Ioo a (2 * a)
    (∀ x y : ℝ, x ∈ I → y ∈ I → x + y = 2 * Real.pi - 2 * a →
      2 * Real.pi - a < adjacentAngle t x + adjacentAngle t y) ∧
    (∀ x y z : ℝ, x ∈ I → y ∈ I → z ∈ I → x + y + z = 2 * Real.pi - a →
      2 * Real.pi + a < adjacentAngle t x + adjacentAngle t y + adjacentAngle t z) ∧
    (∀ x y z : ℝ, x ∈ I → y ∈ I → z ∈ I → x + y + z = 2 * Real.pi →
      2 * Real.pi < adjacentAngle t x + adjacentAngle t y + adjacentAngle t z)

-- TASK M173 | 正向接触五环的全部三元组定向 | 8.1，编码补证 第 5 节 | M170,M153 | 普通 | 从五个连续三元组的正号出发，对每条有向边证明其余各点严格位于同侧。四点公式只先给非负号，零值须由第五点的接触关系排除。
def M173 : Prop :=
  ∀ (X : Points 5) (t : ℝ), Configuration X → MaxLe X t → 0 < t → t ≤ codeQ →
    (∀ i, ⟪X i,X (i+1)⟫ = t) → (∀ i, 0 < turnDet (X i) (X (i+1)) (X (i+2))) →
    cyclicPositive X

-- TASK M174 | 有向边法向量构成的极五边形 | 8.1，编码补证 第 5 节 | - | 普通 | 用有向边的归一化叉积构造五个极点。只假设原五点的单位长度、相邻边等长和全部循环三元组正向，证明极点的定向并逐点计算内角。
def M174 : Prop :=
  ∀ (X : Points 5) (t : ℝ), UnitPoints X → 0 < t → t < 1 →
    (∀ i, ⟪X i,X (i+1)⟫ = t) → cyclicPositive X →
    ∃ N : Points 5, UnitPoints N ∧ cyclicPositive N ∧
      (∀ i (z : E), ⟪N i,z⟫ = turnDet (X i) (X (i+1)) z / Real.sqrt (1-t^2)) ∧
      ∀ i, corner (N i) (N (i+1)) (N (i+2)) = Real.pi - Real.arccos t

-- TASK M175 | 非退化球面三角形内角和下界 | 8.1，编码补证 第 5 节 | - | 普通 | 对正定向三点使用三条边的单位法向量，将三角形内角化为这三个法向量两两夹角的补角，再由球面距离的三角不等式求下界。
def M175 : Prop :=
  ∀ a b c : E, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → 0 < turnDet a b c →
    Real.pi ≤ corner c a b + corner a b c + corner b c a

-- TASK M176 | 正定向球面五边形的内角和下界 | 8.1，编码补证 第 5 节 | M175 | 普通 | 扇形剖分使用三组三角形。先在各顶点的切平面证明射线按次序落在小角内，再把三角形的不等式相加。只涉及角的可加性，不需要任何球面面积公式。
def M176 : Prop :=
  ∀ N : Points 5, UnitPoints N → cyclicPositive N →
    3 * Real.pi ≤ ∑ i : Fin 5, corner (N i) (N (i+1)) (N (i+2))

-- TASK M177 | 排除连续三元组全正的接触五环 | 8.1，编码补证 第 5 节 | M170,M173,M174,M176 | 组合 | 将正向接触五环转为等角的极五边形。其每个内角严格小于三倍圆周率的五分之一，故内角和与球面三角形给出的下界矛盾。
def M177 : Prop :=
  ∀ (X : Points 5) (t : ℝ), Configuration X → MaxLe X t → 0 < t → t ≤ codeQ →
    (∀ i, ⟪X i,X (i+1)⟫ = t) → (∀ i, 0 < turnDet (X i) (X (i+1)) (X (i+2))) → False

end Sphere.Tasks
