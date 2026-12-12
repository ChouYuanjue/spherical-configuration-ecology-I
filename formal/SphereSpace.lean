import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Closeds

/-! Geometric classes, with all orthogonal maps and all permutations. -/
noncomputable section
open Metric
namespace Sphere

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Points (n : ℕ) := Fin n → E
abbrev O := E ≃ₗᵢ[ℝ] E
variable {n : ℕ}

-- Ambient space. Only the points shape X will be used as geometric classes.
abbrev ShapeSpace (n : ℕ) := TopologicalSpace.NonemptyCompacts (Points n)

def Copies (X : Points n) : Set (Points n) :=
  {Y | ∃ Q : O, ∃ σ : Equiv.Perm (Fin n), ∀ i, Y i = Q (X (σ i))}

theorem self_mem_copies (X : Points n) : X ∈ Copies X :=
  ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, fun _ => rfl⟩

private theorem compact_operators :
    IsCompact {A : E →L[ℝ] E | ∀ x, ‖A x‖ = ‖x‖} := by
  apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_id.clm_apply (continuous_const (y := x))).norm continuous_const
  · intro A hA
    rw [mem_closedBall, dist_zero_right]
    exact A.opNorm_le_bound zero_le_one (fun x => by rw [hA x, one_mul])

theorem copies_compact (X : Points n) : IsCompact (Copies X) := by
  let S := {A : E →L[ℝ] E | ∀ x, ‖A x‖ = ‖x‖}
  let F := fun (σ : Equiv.Perm (Fin n)) (A : E →L[ℝ] E) (i : Fin n) => A (X (σ i))
  have he : Copies X = ⋃ σ : Equiv.Perm (Fin n), F σ '' S := by
    ext Y
    constructor
    · rintro ⟨Q,σ,h⟩
      exact Set.mem_iUnion.mpr ⟨σ, Q.toContinuousLinearEquiv.toContinuousLinearMap,
        fun x => Q.norm_map x, (funext h).symm⟩
    · intro hy
      obtain ⟨σ,A,ha,rfl⟩ := Set.mem_iUnion.mp hy
      let L : E →ₗᵢ[ℝ] E := ⟨A.toLinearMap, ha⟩
      exact ⟨L.toLinearIsometryEquiv rfl, σ, fun _ => rfl⟩
  rw [he]
  apply isCompact_iUnion
  intro σ
  apply compact_operators.image
  exact continuous_pi fun i => continuous_id.clm_apply continuous_const

def shape (X : Points n) : ShapeSpace n where
  carrier := Copies X
  isCompact' := copies_compact X
  nonempty' := ⟨X, self_mem_copies X⟩

/-- A single matched pair bounds the distance between the entire orbits. -/
private theorem match_copies {X Y : Points n} {r : ℝ} (hr : 0 ≤ r)
    (Q : O) (σ : Equiv.Perm (Fin n)) (h : ∀ i, dist (X i) (Q (Y (σ i))) ≤ r) :
    ∀ Z ∈ Copies X, ∃ W ∈ Copies Y, dist Z W ≤ r := by
  rintro Z ⟨A,τ,hz⟩
  refine ⟨fun i => A (Q (Y (σ (τ i)))), ⟨Q.trans A, τ.trans σ, fun _ => rfl⟩, ?_⟩
  apply (dist_pi_le_iff hr).mpr
  intro i
  rw [hz i, A.isometry.dist_eq]
  exact h (τ i)

/-- The quotient distance is attained by one common frame and one permutation. -/
theorem shape_dist_le_iff (X Y : Points n) {r : ℝ} (hr : 0 ≤ r) :
    dist (shape X) (shape Y) ≤ r ↔
    ∃ Q : O, ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖X i - Q (Y (σ i))‖ ≤ r := by
  change hausdorffDist (Copies X) (Copies Y) ≤ r ↔ _
  simp only [← dist_eq_norm]
  constructor
  · intro h
    have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
      (show (Copies X).Nonempty from ⟨X,self_mem_copies X⟩)
      (show (Copies Y).Nonempty from ⟨Y,self_mem_copies Y⟩)
      (copies_compact X).isBounded (copies_compact Y).isBounded
    have hi := (infDist_le_hausdorffDist_of_mem (self_mem_copies X) fin).trans h
    obtain ⟨Z, ⟨Q,σ,hz⟩, he⟩ :=
      (copies_compact Y).exists_infDist_eq_dist ⟨Y,self_mem_copies Y⟩ X
    rw [he] at hi
    exact ⟨Q,σ,fun i => by rw [← hz i]; exact (dist_pi_le_iff hr).mp hi i⟩
  · rintro ⟨Q,σ,h⟩
    refine hausdorffDist_le_of_mem_dist hr (match_copies hr Q σ h)
      (match_copies hr Q.symm σ.symm ?_)
    intro i
    rw [← Q.isometry.dist_eq, Q.apply_symm_apply, dist_comm]
    simpa only [Equiv.apply_symm_apply] using h (σ.symm i)

theorem shape_eq_iff (X Y : Points n) :
    shape X = shape Y ↔ ∃ Q : O, ∃ σ : Equiv.Perm (Fin n), ∀ i, X i = Q (Y (σ i)) := by
  simpa only [dist_le_zero, norm_le_zero_iff, sub_eq_zero] using
    shape_dist_le_iff X Y (le_refl (0 : ℝ))

#print axioms Sphere.shape_eq_iff
end Sphere
