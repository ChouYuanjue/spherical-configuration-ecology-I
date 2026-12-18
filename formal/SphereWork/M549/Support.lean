import SphereWork.M549.Twelve
import SphereWork.M549.Parity

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

namespace Contact

def matchEdge (a M w : ℝ) : Prop := (a = M → 0 < w) ∧ (a ≠ M → w = 0)
def supports (X : Points 8) (M : ℝ) (W : Weights) : Prop :=
  ∀ i j, i < j → matchEdge ⟪X i,X j⟫ M (W i j)

lemma matchEdge.off {a M w : ℝ} (ha : a < M) (hw : w = 0) : matchEdge a M w :=
  ⟨fun e => (ha.ne e).elim,fun _ => hw⟩
lemma matchEdge.on {a M w : ℝ} (ha : a = M) (hw : 0 < w) : matchEdge a M w :=
  ⟨fun _ => hw,fun e => (e ha).elim⟩

structure Adjacent (X : Points 8) (M x y : ℝ) : Prop where
  lowX : ⟪X 0,X 1⟫ < M
  lowY : ⟪X 3,X 4⟫ < M
  topX : matchEdge ⟪X 2,X 3⟫ M x
  topY : matchEdge ⟪X 1,X 2⟫ M y
  far : ∀ i, ⟪X i,X (i+3)⟫ < M ∧ ⟪X i,X (i+4)⟫ < M

variable {X : Points 8} {M x y : ℝ} {β : Vec 8}

lemma Adjacent.all (a : Adjacent X M x y) (p : paired X) (i : Fin 8) :
    matchEdge ⟪X i,X (i+1)⟫ M (adj x y i) := by
  have h (i : Fin 8) (u : i.val < 4) : matchEdge ⟪X i,X (i+1)⟫ M (adj x y i) := by
    fin_cases i
    · exact .off a.lowX rfl
    · exact a.topY
    · exact a.topX
    · exact .off a.lowY rfl
    all_goals simp at u
  by_cases u : i.val < 4
  · exact h _ u
  have b : (i+4).val < 4 := (show ∀ i : Fin 8, ¬ i.val < 4 → (i+4).val < 4 by decide) i u
  have e := h _ b
  have k : adj x y (i+4) = adj x y i := by fin_cases i <;> rfl
  rwa [add_right_comm i,T_inner p,k] at e

lemma Adjacent.support (a : Adjacent X M x y) (p : paired X) (l : locked X M)
    (b : ∀ i, 0 < β i) : supports X M (coeff β x y) := by
  let A := fun i j => matchEdge ⟪X i,X j⟫ M (coeff β x y i j)
  have sym (i j) : A j i → A i j := by unfold A; rw [real_inner_comm,coeff_symm]; exact id
  have s1 (i) : A i (i+1) := by unfold A; rw [coeff_adj]; exact a.all p i
  have s2 (i) : A i (i+2) := by unfold A; rw [coeff_step]; exact .on (l i) (b i)
  have s3 (i) : A i (i+3) := by
    apply matchEdge.off (a.far i).1
    fin_cases i <;> simp [coeff,orientedW]
  have s4 (i) : A i (i+4) := by
    apply matchEdge.off (a.far i).2
    fin_cases i <;> simp [coeff,orientedW]
  intro i j hij
  obtain ⟨d,rfl⟩ : ∃ d : Fin 8, j = i+d := ⟨j-i,by abel⟩
  rcases fin8_cases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hij
  · exact s1 i
  · exact s2 i
  · exact s3 i
  · exact s4 i
  · apply sym
    have r := s3 (i+5)
    rwa [show i+5+3 = i by rw [add_assoc]; exact add_eq_left.mpr rfl] at r
  · apply sym
    have r := s2 (i+6)
    rwa [show i+6+2 = i by rw [add_assoc]; exact add_eq_left.mpr rfl] at r
  · apply sym
    have r := s1 (i+7)
    rwa [show i+7+1 = i by rw [add_assoc]; exact add_eq_left.mpr rfl] at r

lemma supports.rank (s : supports X M (coeff β x y)) (a : independent X) : Lift.RowFull X M :=
  row_subset a fun i j h e => nonzero_possible ((s i j h).1 e).ne'

lemma supports.positive {f : ℝ → ℝ} {W : Weights} (s : supports X M W)
    (st : Stationary f W X) (c : ∀ v, Tangent X v → ¬ Rotational X v → kernel X M v →
      0 < Q f W X v) : positiveContact X M f := by
  refine ⟨W,s,fun v h => (D_eq f W X v).symm.trans (st v h),?_⟩
  intro v hv n k
  have r : kernel X M v := by
    intro i j ne e
    rcases ne.lt_or_gt with h|h
    · exact k i j h e
    · rw [Lift.edgeD_symm]
      exact k j i h ((real_inner_comm _ _).trans e)
  refine lt_of_lt_of_eq (c v hv n r) ?_
  rw [Q_eq]
  congr 1
  unfold sumE
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  by_cases e : ⟪X i,X j⟫ = M
  · rw [accel,e]
  rw [(s i j (Finset.mem_filter.mp hj).2).2 e,zero_mul,zero_mul]

end Contact

end Sphere.Proofs.M549Work
