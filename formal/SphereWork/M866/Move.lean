import SphereWork.M866.Control
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
namespace Sphere.Proofs.M866Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

abbrev P := Points 7
abbrev Perm := Equiv.Perm (Fin 7)
abbrev Params := Vec 6 × Vec 6

def move (Q : O) (σ : Perm) (X : P) : P := fun i => Q (X (σ i))

variable {X : P} (Q : O) (σ : Perm)

lemma unmove (X : P) : move Q.symm σ.symm (move Q σ X) = X := by
  funext i
  simp [move]

lemma move_analytic (X : P) : AnalyticAt ℝ (move Q σ) X := by
  let A : P →ₗ[ℝ] P :=
    { toFun := move Q σ
      map_add' := by intro x y; funext i; simp [move]
      map_smul' := by intro a x; funext i; simp [move] }
  exact A.toContinuousLinearMap.analyticAt X

lemma move_config (h : Configuration X) : Configuration (move Q σ X) :=
  ⟨Q.injective.comp (h.1.comp σ.injective),fun _ => (Q.norm_map _).trans (h.2 _)⟩

lemma move_full (h : FullRank X) : FullRank (move Q σ X) := by
  let L := Q.toLinearEquiv.toLinearMap
  have he : Set.range (move Q σ X) = L '' Set.range X := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨X (σ i),⟨_,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨σ.symm j,by simp [move,L]⟩
  rw [FullRank,he,← Submodule.map_span,h,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr Q.surjective

lemma dot_mem {i j : Fin 7} (h : i ≠ j) : ⟪X i,X j⟫ ∈ InnerValues X := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,j,h,rfl⟩
  · exact ⟨j,i,h,real_inner_comm _ _⟩

lemma move_values : InnerValues (move Q σ X) ⊆ InnerValues X := by
  rintro _ ⟨i,j,h,rfl⟩
  simp only [move,Q.inner_map_map]
  exact dot_mem (σ.injective.ne h.ne)

lemma move_preserves {R : O} (h : Preserves (move Q σ X) R) :
    Preserves X (Q.trans (R.trans Q.symm)) := by
  have mem (y) : Q y ∈ Set.range (move Q σ X) ↔ y ∈ Set.range X := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨σ i,Q.injective hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i,by simp [move]⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (mem _).mp
    change Q (Q.symm (R (Q x))) ∈ _
    rw [Q.apply_symm_apply,← h]
    exact ⟨_,(mem x).mpr hx,rfl⟩
  · intro hy
    have h' := (mem y).mpr hy
    rw [← h] at h'
    obtain ⟨_,⟨i,rfl⟩,he⟩ := h'
    refine ⟨X (σ i),⟨_,rfl⟩,?_⟩
    exact Q.symm_apply_eq.mpr he

lemma move_small (h : smallSeven X) : smallSeven (move Q σ X) := by
  refine ⟨move_config Q σ h.1,?_,?_⟩
  · intro i j hij
    obtain ⟨a,b,hab,he⟩ := move_values Q σ
      (show ⟪move Q σ X i, move Q σ X j⟫ ∈ InnerValues (move Q σ X) from ⟨i,j,hij,rfl⟩)
    exact he.trans_le (h.2.1 a b hab)
  · apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨⟨LinearIsometryEquiv.refl ℝ E,rfl⟩,by simp [Preserves]⟩,?_⟩
    rintro _ ⟨⟨R,rfl⟩,hr⟩
    let V := Q.trans (R.trans Q.symm)
    have hv : (V : E → E) ∈ FullGroup X := ⟨⟨V,rfl⟩,move_preserves Q σ hr⟩
    rw [h.2.2,Set.mem_singleton_iff] at hv
    funext y
    obtain ⟨x,rfl⟩ := Q.surjective y
    exact Q.symm_apply_eq.mp (congrFun hv x)

end Sphere.Proofs.M866Work
