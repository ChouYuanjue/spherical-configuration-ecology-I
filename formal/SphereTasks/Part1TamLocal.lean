import SphereTasks.Part1TamBase
import SphereTasks.Part1TamGraph
import SphereTasks.Part1TamAngles

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Tasks
namespace Coding
variable {n : ℕ}

def angleAt (X : Points n) (t : ℝ) (a b : Fin n) : ℝ :=
  Real.arccos ((⟪X a,X b⟫ - t^2)/(1-t^2))

def NextRay (X : Points n) (t : ℝ) (a v b : Fin n) : Prop :=
  contact X t v a ∧ contact X t v b ∧ 0 < turnDet (X a) (X v) (X b) ∧
  ¬ ∃ c, contact X t v c ∧ 0 < turnDet (X a) (X v) (X c) ∧ 0 < turnDet (X c) (X v) (X b)

def Fan (X : Points n) (t : ℝ) (v : Fin n) : Prop :=
  ∃ (d : ℕ) (_hd : NeZero d) (u : Fin d → Fin n),
    (d = 3 ∨ d = 4) ∧ Function.Injective u ∧
    (∀ i, contact X t v i ↔ ∃ a, u a = i) ∧
    (∀ i j, NextRay X t i v j ↔ ∃ a, u a = i ∧ u (a+1) = j) ∧
    (∑ a, angleAt X t (u a) (u (a+1))) = 2*Real.pi ∧
    ∀ a, alpha t ≤ angleAt X t (u a) (u (a+1)) ∧
      angleAt X t (u a) (u (a+1)) < Real.pi ∧
      (angleAt X t (u a) (u (a+1)) = alpha t ↔ contact X t (u a) (u (a+1)))

def SquareContact (X : Points n) (t : ℝ) (a b c d : Fin n) : Prop :=
  a ≠ c ∧ b ≠ d ∧ contact X t a b ∧ contact X t b c ∧
  contact X t c d ∧ contact X t d a ∧ ¬ contact X t a c ∧ ¬ contact X t b d

def ShortCorners (X : Points n) (t : ℝ) : Prop :=
  ∀ a b c, a ≠ c → contact X t b a → contact X t b c →
    (contact X t a c ∨ ∃ d, SquareContact X t a b c d) →
    NextRay X t a b c ∨ NextRay X t c b a

def SquareAngles (X : Points n) (t : ℝ) : Prop :=
  ∀ a b c d, SquareContact X t a b c d →
    alpha t < angleAt X t a c ∧ angleAt X t a c < 2*alpha t ∧
    angleAt X t b d = adjacentAngle t (angleAt X t a c)

structure LocalFacts (X : Points n) (t : ℝ) : Prop where
  fans : ∀ v, (∃ a, contact X t v a) → Fan X t v
  short : ShortCorners X t
  squares : SquareAngles X t

end Coding
open Coding

-- TASK M149 | 切平面方位与闭半圆判据 | 8.1，编码补证 第 3 节 | - | 普通 | 在有效顶点的切平面选取正交基。把所有接触邻点投影为同一圆上的方向，固定统一的行列式符号，证明方向单射及每个开半圆都有邻点。
def M149 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t →
    ∀ v, (∃ a, contact X t v a) → ∃ θ : Fin n → ℝ,
      (∀ i, contact X t v i → θ i ∈ Set.Ico 0 (2*Real.pi)) ∧
      (∀ i j, contact X t v i → contact X t v j →
        (θ i = θ j → i = j) ∧
        ⟪X i,X j⟫ = t^2+(1-t^2)*Real.cos (θ j-θ i) ∧
        turnDet (X i) (X v) (X j) = (1-t^2)*Real.sin (θ j-θ i)) ∧
      ∀ r : ℝ, ∃ i, contact X t v i ∧ 0 < Real.cos (θ i-r)

-- TASK M154 | 循环排序、度数与间隙求和 | 8.1，编码补证 第 3 节 | M149,M170 | 普通 | 将方位从小到大排列并补上跨越起点的一段。证明每个间隙都在给定角区间内，以及行列式判定的有向相邻关系恰好是模度数的后继。
def M154 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t →
    ∀ v, (∃ a, contact X t v a) → Fan X t v

-- TASK M155 | 三角形与诱导四环占据连续间隙 | 8.1，编码补证 第 3 节 | M153 | 普通 | 在任一接触三角形或诱导四环中，证明相邻两条边在切向方向的小弧内部没有其他接触邻点。必须指明正向或反向的一个后继成立。
def M155 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → ShortCorners X t

-- TASK M156 | 从几何条件得到有限图输入 | 8.1，编码补证 第 3 节、第 6 节 | M153,M154,M155,M170 | 普通 | 对完整接触关系核实无环、对称、非空、度数、共邻点数、三角形数和标出对的全部限制，包含可能存在的孤立点。将结论送入纯图分类。
def M156 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → Eligible (contact X t)

-- TASK M157 | 四环的余切积与角的严格范围 | 8.1，编码补证 第 3 节、第 4 节 | M153,M155,M154,M170 | 普通 | 用两个共邻点的恒等式导出诱导四环相邻两角的余切积。把余切积转换为相邻角函数，证明开区间界，供后续严格不等式使用。
def M157 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t → SquareAngles X t

-- TASK M158 | 有向边上的短环与余下间隙 | 8.1，编码补证 第 5 节、第 8 节 | M153,M154,M155 | 普通 | 将三角形和诱导四环放在同一条有向边后继规则下。每一短环可以选择一个方向使各步均为后继，后继和前驱唯一。无需假设接触图给出球面胞腔分解。
def M158 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Stable X t →
    (∀ a b, contact X t a b →
      (∃! c, NextRay X t a b c) ∧ (∃! c, NextRay X t c a b)) ∧
    (∀ a b c, contact X t a b → contact X t b c → contact X t c a →
      (NextRay X t a b c ∧ NextRay X t b c a ∧ NextRay X t c a b) ∨
      (NextRay X t c b a ∧ NextRay X t b a c ∧ NextRay X t a c b)) ∧
    ∀ a b c d, SquareContact X t a b c d →
      (NextRay X t a b c ∧ NextRay X t b c d ∧ NextRay X t c d a ∧ NextRay X t d a b) ∨
      (NextRay X t c b a ∧ NextRay X t b a d ∧ NextRay X t a d c ∧ NextRay X t d c b)

end Sphere.Tasks
