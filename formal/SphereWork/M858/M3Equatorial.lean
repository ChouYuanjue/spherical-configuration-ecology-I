import SphereWork.M858.M3Block

/-! Equatorial-side axial stress coefficient lemma in the M3 namespace. -/
noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks

namespace Sphere.Proofs.M858Work

lemma equatorial_stress_coeff_zero_M3
    {X : Points 7} (hconf : Configuration X) {i p : Fin 7} (hip : i ≠ p)
    {A : Finset (Fin 7)} (hiA : i ∉ A) (hpA : p ∈ A)
    (heq : ∀ q ∈ A, ⟪X q, X i⟫ = 0)
    {a : EdgeSpace 7} (ha : NormalStress X a)
    (hsupp : ∀ e : ChordIndex 7,
      ¬ (e.1.1 ∈ insert i A ∧ e.1.2 ∈ insert i A) → a e = 0) :
    symCoeff a i p = 0 := by
  classical
  have hrow : RowParallel X a :=
    (normalStress_iff_rowParallel X a hconf.2).mp ha
  obtain ⟨c, hc⟩ := hrow p
  have hrow_inner : ⟪X i, rowVec X a p⟫ =
      ∑ q : Fin 7, symCoeff a p q * ⟪X i, X q⟫ := by
    rw [rowVec, inner_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [real_inner_smul_right]
  have hzero : (∑ q : Fin 7, symCoeff a p q * ⟪X i, X q⟫) = 0 := by
    rw [← hrow_inner, hc, real_inner_smul_right]
    have hpi : ⟪X i, X p⟫ = 0 := by
      rw [real_inner_comm]
      exact heq p hpA
    rw [hpi, mul_zero]
  have hsum_eq : (∑ q : Fin 7, symCoeff a p q * ⟪X i, X q⟫) = symCoeff a p i := by
    rw [Finset.sum_eq_single i]
    · simp [real_inner_self_eq_norm_sq, hconf.2 i]
    · intro q hq hqi
      by_cases hqA : q ∈ A
      · rw [real_inner_comm, heq q hqA, mul_zero]
      · have hqU : q ∉ insert i A := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hqi, hqA⟩
        have hnot : ¬ (p ∈ insert i A ∧ q ∈ insert i A) := fun h => hqU h.2
        rw [symCoeff_eq_zero_of_not_edgesIn
          (U := insert i A) (a := a)
          (fun e he => hsupp e (by
            intro hboth
            exact he ⟨by simpa using hboth.1, by simpa using hboth.2⟩)) hnot,
          zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hpi_coeff : symCoeff a p i = 0 := by
    rw [← hsum_eq, hzero]
  rw [symCoeff_symm]
  exact hpi_coeff

end Sphere.Proofs.M858Work
