import SphereWork.M861.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere
open Sphere.Tasks

namespace SphereWork.M861

/-- Membership in the class-constant space as a pointwise condition. -/
lemma mem_edgeClasses_iff {n : ℕ} (X : Points n) (b : EdgeSpace n) :
    b ∈ edgeClasses X ↔
      ∀ e h : ChordIndex n, gramEdges X e = gramEdges X h → b e = b h := by
  classical
  let r : ChordIndex n → ChordIndex n → Prop :=
    fun e h => gramEdges X e = gramEdges X h
  change b ∈ constantOnEdges r ↔ ∀ e h, r e h → b e = b h
  let C : Submodule ℝ (EdgeSpace n) :=
    { carrier := {x | ∀ e h, r e h → x e = x h}
      zero_mem' := by intro e h _; rfl
      add_mem' := by intro x y hx hy e h heh; simp [hx e h heh, hy e h heh]
      smul_mem' := by intro c x hx e h heh; simp [hx e h heh] }
  have hspan : Submodule.span ℝ {x : EdgeSpace n | ∀ e h, r e h → x e = x h} = C := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun x hx => hx)
    · intro x hx
      exact Submodule.subset_span hx
  unfold constantOnEdges
  rw [hspan]
  rfl

lemma proj_self_adjoint {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) (x y : EdgeSpace n) :
    edgeScalar (proj V x) y = edgeScalar x (proj V y) := by
  rw [← inner_edgeToE, ← inner_edgeToE]
  let P := edgeToE n
  have hx : P x = P (proj V x) + (P x - P (proj V x)) := by abel
  have hy : P y = P (proj V y) + (P y - P (proj V y)) := by abel
  have hxperp : ∀ z ∈ orthE V, ⟪P x - P (proj V x), z⟫ = 0 := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := (Submodule.mem_map.mp hz)
    have hvE : P v ∈ orthE V := (mem_orthE_iff).2 hv
    have hstar := (orthE V).starProjection_inner_eq_zero (P x) (P v) hvE
    have hproj : P (proj V x) = (orthE V).starProjection (P x) := by
      rw [edgeToE_proj_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [← hzv]
    change ⟪P x - P (proj V x), P v⟫ = 0
    rw [hproj]
    exact hstar
  have hyperp : ∀ z ∈ orthE V, ⟪P y - P (proj V y), z⟫ = 0 := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := (Submodule.mem_map.mp hz)
    have hvE : P v ∈ orthE V := (mem_orthE_iff).2 hv
    have hstar := (orthE V).starProjection_inner_eq_zero (P y) (P v) hvE
    have hproj : P (proj V y) = (orthE V).starProjection (P y) := by
      rw [edgeToE_proj_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [← hzv]
    change ⟪P y - P (proj V y), P v⟫ = 0
    rw [hproj]
    exact hstar
  have hpx : P (proj V x) ∈ orthE V := (mem_orthE_iff).2 (proj_mem V x)
  have hpy : P (proj V y) ∈ orthE V := (mem_orthE_iff).2 (proj_mem V y)
  have hzero1 : ⟪P (proj V x), P y - P (proj V y)⟫ = 0 := by
    rw [real_inner_comm]
    exact hyperp _ hpx
  have step1 : ⟪P (proj V x), P y⟫ = ⟪P (proj V x), P (proj V y)⟫ := by
    conv_lhs => rw [hy]
    rw [inner_add_right, hzero1, add_zero]
  have step2 : ⟪P (proj V x), P (proj V y)⟫ = ⟪P x, P (proj V y)⟫ := by
    rw [hx, inner_add_left, hxperp _ hpy, add_zero]
  exact step1.trans step2

lemma proj_fixed_iff_mem {n : ℕ} (V : Submodule ℝ (EdgeSpace n)) (x : EdgeSpace n) :
    proj V x = x ↔ x ∈ V := by
  constructor
  · intro h
    rw [← h]
    exact proj_mem V x
  · exact proj_eq_self V

/-- If `preservesClasses X S`, then `proj S` maps `gramTangent X` into itself. -/
lemma preservesClasses_proj_S_mem_T {n : ℕ} (X : Points n)
    (hpres : preservesClasses X (edgeClasses X)) :
    ∀ t ∈ gramTangent X, proj (edgeClasses X) t ∈ gramTangent X := by
  classical
  let T := gramTangent X
  let S := edgeClasses X
  let PE : EEdge n →L[ℝ] EEdge n := (orthE T).starProjection
  let QE : EEdge n →L[ℝ] EEdge n := (orthE S).starProjection
  have hPQ : ∀ s ∈ S, proj T s ∈ S := by
    intro s hs
    obtain ⟨w, hwT, hwS, horth⟩ := hpres s hs
    have heq : proj T s = w := eq_proj_of_mem_orth T hwT horth
    simpa [heq] using hwS
  have hQPQ : QE ∘L PE ∘L QE = PE ∘L QE := by
    apply ContinuousLinearMap.ext
    intro y
    have hyS : QE y ∈ orthE S := (orthE S).starProjection_apply_mem y
    let s : EdgeSpace n := (edgeToE n).symm (QE y)
    have hsE : edgeToE n s = QE y := (edgeToE n).apply_symm_apply (QE y)
    have hs : s ∈ S := by
      rw [← mem_orthE_iff, hsE]
      exact hyS
    have hP : proj T s ∈ S := hPQ s hs
    have hPEQ : PE (QE y) = edgeToE n (proj T s) := by
      rw [← hsE]
      simp only [PE, Submodule.coe_orthogonalProjectionOnto_apply, edgeToE_proj_apply]
    have hPEQ_mem : PE (QE y) ∈ orthE S := by
      rw [hPEQ]
      exact (mem_orthE_iff).2 hP
    have hfix : QE (PE (QE y)) = PE (QE y) :=
      (orthE S).starProjection_eq_self_iff.mpr hPEQ_mem
    simpa [ContinuousLinearMap.comp_apply] using hfix
  have hPEadj : ContinuousLinearMap.adjoint PE = PE := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact (orthE T).inner_starProjection_left_eq_right x y
  have hQEadj : ContinuousLinearMap.adjoint QE = QE := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact (orthE S).inner_starProjection_left_eq_right x y
  have hQP : QE ∘L PE = PE ∘L QE := by
    have hadj := congrArg ContinuousLinearMap.adjoint hQPQ
    simp only [ContinuousLinearMap.adjoint_comp, hQEadj, hPEadj,
      ContinuousLinearMap.comp_assoc] at hadj
    have h1 : QE ∘L (PE ∘L QE) = PE ∘L QE := by
      simpa [ContinuousLinearMap.comp_assoc] using hQPQ
    exact hadj.symm.trans h1
  intro t ht
  have htE : edgeToE n t ∈ orthE T := (mem_orthE_iff).2 ht
  have hPfix : PE (edgeToE n t) = edgeToE n t :=
    (orthE T).starProjection_eq_self_iff.mpr htE
  have hfix : PE (QE (edgeToE n t)) = QE (edgeToE n t) := by
    have := congrArg (fun f : EEdge n →L[ℝ] EEdge n => f (edgeToE n t)) hQP
    simpa [ContinuousLinearMap.comp_apply, hPfix] using this.symm
  have hmemE : edgeToE n (proj S t) ∈ orthE T := by
    have hproj : edgeToE n (proj S t) = QE (edgeToE n t) := by
      rw [edgeToE_proj_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hproj]
    exact (orthE T).starProjection_eq_self_iff.mp hfix
  exact (mem_orthE_iff).mp hmemE

/-- The reflection `2 P_S - I`. -/
noncomputable def refl {n : ℕ} (S : Submodule ℝ (EdgeSpace n)) :
    EdgeSpace n →ₗ[ℝ] EdgeSpace n :=
  (2 : ℝ) • proj S - LinearMap.id

lemma refl_apply {n : ℕ} (S : Submodule ℝ (EdgeSpace n)) (x : EdgeSpace n) :
    refl S x = (2 : ℝ) • proj S x - x := rfl

lemma refl_self_adjoint {n : ℕ} (S : Submodule ℝ (EdgeSpace n)) (x y : EdgeSpace n) :
    edgeScalar (refl S x) y = edgeScalar x (refl S y) := by
  have h := proj_self_adjoint S x y
  simp only [refl_apply, edgeScalar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  have hx : ∑ e : ChordIndex n, (2 * proj S x e - x e) * y e
      = 2 * (∑ e, proj S x e * y e) - ∑ e, x e * y e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hy : ∑ e : ChordIndex n, x e * (2 * proj S y e - y e)
      = 2 * (∑ e, x e * proj S y e) - ∑ e, x e * y e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hx, hy, h]

lemma refl_mem_T {n : ℕ} (X : Points n) (hpres : preservesClasses X (edgeClasses X)) :
    ∀ t ∈ gramTangent X, refl (edgeClasses X) t ∈ gramTangent X := by
  intro t ht
  have h1 : proj (edgeClasses X) t ∈ gramTangent X := preservesClasses_proj_S_mem_T X hpres t ht
  have h2 : (2 : ℝ) • proj (edgeClasses X) t ∈ gramTangent X := (gramTangent X).smul_mem 2 h1
  have h3 : (2 : ℝ) • proj (edgeClasses X) t - t ∈ gramTangent X :=
    (gramTangent X).sub_mem h2 ht
  rw [refl_apply]
  exact h3

lemma refl_preserves_normal {n : ℕ} (X : Points n)
    (hpres : preservesClasses X (edgeClasses X)) {a : EdgeSpace n}
    (ha : ∀ t ∈ gramTangent X, edgeScalar a t = 0) :
    ∀ t ∈ gramTangent X, edgeScalar (refl (edgeClasses X) a) t = 0 := by
  intro t ht
  rw [refl_self_adjoint]
  exact ha (refl (edgeClasses X) t) (refl_mem_T X hpres t ht)

lemma refl_gramEdges {n : ℕ} (X : Points n) :
    refl (edgeClasses X) (gramEdges X) = gramEdges X := by
  have hg : gramEdges X ∈ edgeClasses X := by
    rw [mem_edgeClasses_iff]
    intro e h heh
    exact heh
  rw [refl_apply, proj_eq_self (edgeClasses X) hg]
  module

end SphereWork.M861
