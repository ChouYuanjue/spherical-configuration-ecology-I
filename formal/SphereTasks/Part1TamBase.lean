import SphereTasks.Part5B

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Tasks
namespace Coding
variable {n : ℕ}

def Isolated (X : Points n) (t : ℝ) : Prop :=
  ∃ i, ∀ j, j ≠ i → ⟪X i,X j⟫ < t

def Blocked (X : Points n) (t : ℝ) : Prop :=
  ∀ i, (∃ j, j ≠ i ∧ ⟪X i,X j⟫ = t) →
    ∀ v : E, ⟪X i,v⟫ = 0 → v ≠ 0 →
      ∃ j, j ≠ i ∧ ⟪X i,X j⟫ = t ∧ 0 < ⟪v,X j⟫

def contacts (X : Points n) (t : ℝ) : ℕ :=
  {e : Fin n × Fin n | e.1 < e.2 ∧ ⟪X e.1,X e.2⟫ = t}.ncard

def Attain (n : ℕ) (q : ℝ) : Prop :=
  ∀ X : Points n, Configuration X → MaxLe X q →
    ∃ t, 0 < t ∧ t ≤ q ∧ (∃ Y : Points n, Configuration Y ∧ MaxEq Y t) ∧
      ∀ Z : Points n, Configuration Z → ¬ MaxLt Z t

def Move (n : ℕ) : Prop :=
  ∀ (X : Points n) (t : ℝ), Configuration X → MaxEq X t → 0 < t →
    ¬ Blocked X t → ∃ Y : Points n, Configuration Y ∧ MaxLe Y t ∧
       Isolated Y t ∧ contacts Y t < contacts X t

def Classify (n : ℕ) (q : ℝ) (T : Points n → Prop) : Prop :=
  ∀ (Y : Points n) (t : ℝ), Configuration Y → MaxEq Y t → 0 < t → t ≤ q →
    Blocked Y t → t = q ∧ ¬ Isolated Y t ∧ T Y

def Cycle (Y : Points 8) : Prop :=
  ∃ p : Equiv.Perm (Fin 8), ∀ i,
    ⟪Y (p i), Y (p (i+1))⟫ = codeQ ∧ ⟪Y (p i), Y (p (i+2))⟫ = codeQ

def ReadCycle : Prop :=
  ∀ Y : Points 8, Configuration Y → Cycle Y →
    ∃ σ : Equiv.Perm (Fin 8), ∀ i j, ⟪Y i,Y j⟫ = eightStepValue (σ j - σ i)

def contact (X : Points n) (t : ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ⟪X i,X j⟫ = t

structure Stable (X : Points n) (t : ℝ) : Prop where
  config : Configuration X
  attained : MaxEq X t
  pos : 0 < t
  upper : t ≤ codeQ
  blocked : Blocked X t

def Limits (n : ℕ) (t : ℝ) : Prop :=
  (n = 7 ∧ isCodeRoot codeM ∧ t ≤ codeM) ∨ (n = 8 ∧ 57/250 < t)

end Coding
open Coding

-- TASK M150 | 有序矩与两种点数的严格粗界 | 8.1，编码补证 第 2 节 | - | 普通 | 在三维单位球面上对有序点对求和，含对角项。用二阶矩排除七点及八点的非正上界，再用三阶矩将八点的上界严格推过 57/250。结论对任意给定的逐边上界成立。
def M150 : Prop :=
  ∀ {n : ℕ}, (n = 7 ∨ n = 8) → ∀ (X : Points n) (t : ℝ),
    Configuration X → MaxLe X t → 0 < t ∧ (n = 8 → 57/250 < t)

-- TASK M151 | 最大内积的最小值与正性 | 8.1，编码补证 第 2 节 | M150 | 普通 | 从给定的可行上界出发，在允许重合的紧空间先取最小值，随后证明取得者确实互异。保留对任意其他构型的严格改进排除，供后续移动使用。
def M151 : Prop :=
  ∀ {n : ℕ}, (n = 7 ∨ n = 8) → ∀ q : ℝ, Attain n q

-- TASK M152 | 切向移动严格减少接触数 | 8.1，编码补证 第 2 节 | - | 普通 | 只移动一个有接触邻点但可沿切向移动的点。要同时保留构型互异、所有边上界、移动后的孤立点，以及无序接触对数严格下降。
def M152 : Prop := ∀ n : ℕ, Move n

-- TASK M153 | 两个共邻点的向量和与对角线恒等式 | 8.1，编码补证 第 3 节 | - | 普通 | 证明两不同球面点至多有两个共邻点。若恰有两个，给出它们的和向量和两组相对顶点内积的乘积公式。此处不要求最大性、不可移动性或对角线非接触，等号恢复也要使用此结论。
def M153 : Prop :=
  ∀ {n : ℕ} (X : Points n) (t : ℝ), Configuration X → 0 < t → t < 1 →
    ∀ i k : Fin n, i ≠ k →
      {j | contact X t i j ∧ contact X t k j}.ncard ≤ 2 ∧
      ∀ j l, j ≠ l → contact X t i j → contact X t k j →
        contact X t i l → contact X t k l →
        X j + X l = (2*t/(1+⟪X i,X k⟫)) • (X i + X k) ∧
        (1+⟪X i,X k⟫)*(1+⟪X j,X l⟫) = 4*t^2

-- TASK M159 | 用最少接触数回推任意取等构型 | 8.1，编码补证 第 2 节 | M151,M152 | 组合 | 设不可移动构型已经分类，且其中没有孤立点。通过一次带析取条件的自然数极小化，同时把下界与任意给定构型的等号类型传回原问题。参数 T 可取七点接触标号或八点循环标号。
def M159 : Prop :=
  ∀ {n : ℕ}, (n = 7 ∨ n = 8) → ∀ (q : ℝ) (T : Points n → Prop),
    Classify n q T → ∀ X : Points n, Configuration X → MaxLe X q → MaxEq X q ∧ T X

end Sphere.Tasks
