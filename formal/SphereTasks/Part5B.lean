import SphereTasks.Part5

noncomputable section
open scoped RealInnerProductSpace BigOperators
open MeasureTheory
namespace Sphere.Tasks

-- 七点按北极、上环第一点、下环第一点、上环第二点、下环第二点等交错编号。
def sevenCodeEdges : Set (Fin 7 × Fin 7) :=
  {(0,1), (0,3), (0,5), (1,2), (2,3), (3,4), (4,5), (5,6), (1,6), (2,4), (4,6), (2,6)}

def hasSevenCodeEdges (X : Points 7) : Prop :=
  ∃ σ : Equiv.Perm (Fin 7), ∀ e ∈ sevenCodeEdges, ⟪X (σ e.1), X (σ e.2)⟫ = codeM

-- TASK M586 | 七点编码的全局下界 | 8.1，七点严格更优排除 | M159,M189 | 组合 | 在全部七点构型上排除严格小于参照根的情形。用回推定理和七点不可移动构型的分类，直接找到一条达到参照值的边，与严格上界矛盾。
def M586 : Prop :=
  ∀ X : Points 7, Configuration X → ¬ MaxLt X codeM

-- TASK M587 | 七点等号构型的十二条接触边 | 8.1、8.2，七点等号的接触图 | M159,M189 | 组合 | 对给定七点构型使用回推定理，取出目标接触标号。原构型未预先编号为北极及两环，置换由七点分类和无孤立点性一起给出。
def M587 : Prop :=
  ∀ X : Points 7, Configuration X → MaxEq X codeM → hasSevenCodeEdges X

-- TASK M588 | 七点接触边确定完整内积表 | 8.2，七点等号的几何恢复 | M517,M190,M191 | 组合 | 按给定置换重排原构型后，两组点具有完全相同的有标号接触等式。用统一的刚性结论逐项比较内积，再用逆置换恢复原标号。
def M588 : Prop :=
  ∀ X : Points 7, Configuration X → MaxLe X codeM → hasSevenCodeEdges X →
    ∃ σ : Equiv.Perm (Fin 7), ∀ i j, ⟪X i,X j⟫ = ⟪optSeven (σ i),optSeven (σ j)⟫

-- 下标的差取 Fin 8 的模八减法。第零项是对角内积。
def eightStepValue (j : Fin 8) : ℝ :=
  ![1, codeQ, codeQ, -3*codeQ, 2*codeQ-1, -3*codeQ, codeQ, codeQ] j

-- TASK M589 | 八点编码的交替标号和步距内积表 | 8.4，标准代表 | - | 普通 | 按方位每次递增四十五度、上下层交替的次序编号。将偶数下标零二四六依次送到上环的前四个位置，奇数下标一三五七送到下环的后四个位置。逐步距代入两点内积公式，核实步距一、二的十六条接触边，步距三、四的严格余量以及对角值。证明八点确为互异单位点并且达到所给最大内积。
def M589 : Prop :=
  Configuration optEight ∧ MaxEq optEight codeQ ∧
    (∃ σ : Equiv.Perm (Fin 8), ∀ i, optEight i = antiprism codeQ (σ i)) ∧
    ∀ i j, ⟪optEight i,optEight j⟫ = eightStepValue (j-i)

-- TASK M590 | 八点编码的全局下界 | 8.1，八点严格更优排除 | M159,M188 | 组合 | 即使不预设任何对称性，八点构型也不能严格改善参照上界。用八点不可移动构型的分类和回推定理得到一条取等边，与假设矛盾。
def M590 : Prop :=
  ∀ X : Points 8, Configuration X → ¬ MaxLt X codeQ

-- TASK M591 | 八点等号构型的循环标号 | 8.1、8.4，八点等号的几何恢复 | M159,M188,M192 | 组合 | 回推定理给出任一八点取等构型的循环标号。向同一构型应用步距恢复定理，以一个置换同时匹配所有有序点对。
def M591 : Prop :=
  ∀ X : Points 8, Configuration X → MaxEq X codeQ →
    ∃ σ : Equiv.Perm (Fin 8), ∀ i j, ⟪X i,X j⟫ = eightStepValue (σ j - σ i)

/-- 在两种点数中统一把逐边严格界和等号内积表转回几何商上的最大内积命题。 -/
theorem codeComparison {n : ℕ} {X Y : Points n} {q : ℝ}
    (hX : Configuration X) (hY : MaxEq Y q) (hbound : ¬ MaxLt X q)
    (hshape : shape X = shape Y ↔ ∃ σ : Equiv.Perm (Fin n),
      ∀ i j, ⟪X i,X j⟫ = ⟪Y (σ i),Y (σ j)⟫)
    (hcase : MaxEq X q → ∃ σ : Equiv.Perm (Fin n),
      ∀ i j, ⟪X i,X j⟫ = ⟪Y (σ i),Y (σ j)⟫) :
    q ≤ maxDot X ∧ (maxDot X = q ↔ shape X = shape Y) := by
  have hb : BddAbove (InnerValues X) := by
    refine ⟨1, ?_⟩
    rintro t ⟨i, j, _, rfl⟩
    simpa [hX.2 i, hX.2 j] using real_inner_le_norm (X i) (X j)
  have le (i j : Fin n) (hij : i < j) : ⟪X i,X j⟫ ≤ maxDot X :=
    le_csSup hb ⟨i, j, hij, rfl⟩
  have hit : ∃ i j, i < j ∧ q ≤ ⟪X i,X j⟫ := by
    by_contra hn
    exact hbound fun i j hij => lt_of_not_ge fun h => hn ⟨i,j,hij,h⟩
  obtain ⟨i, j, hij, hq⟩ := hit
  have hlow := hq.trans (le i j hij)
  refine ⟨hlow, ?_, ?_⟩
  · intro he
    refine hshape.mpr (hcase ⟨fun a b hab => (le a b hab).trans he.le, i, j, hij, ?_⟩)
    exact le_antisymm hq ((le i j hij).trans he.le)
  · intro he
    obtain ⟨σ, hs⟩ := hshape.mp he
    refine le_antisymm (csSup_le ⟨_, i, j, hij, rfl⟩ ?_) hlow
    rintro t ⟨a, b, hab, rfl⟩
    rw [hs a b]
    rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with h | h
    · exact hY.1 _ _ h
    · rw [real_inner_comm]
      exact hY.1 _ _ h

end Sphere.Tasks
