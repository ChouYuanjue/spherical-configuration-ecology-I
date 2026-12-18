import SphereWork.M819.Basic
import SphereWork.M819.Analysis

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

/-- A globally `C²` extension of a potential with finite spectrum. -/
lemma exists_global_contDiff_of_finiteSpectrum {f : ℝ → ℝ} {k : ℕ}
    (hf : FiniteSpectrum f k) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ (∀ t : ℝ, t < 1 → F t = f t) ∧
      FiniteSpectrum F k := by
  obtain ⟨hk, w, lam, c, hpos, hrep⟩ := hf
  let F : ℝ → ℝ := fun t => c + ∑ j : Fin k, w j * Real.exp (lam j * t)
  have hFcd : ContDiff ℝ 2 F := by
    refine contDiff_const.add (ContDiff.sum fun j _ => ?_)
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine ⟨F, hFcd, fun t ht => (hrep t ht).symm, ?_⟩
  refine ⟨hk, w, lam, c, hpos, fun t _ => rfl⟩

lemma energy_eq_of_eq_on_Iio {f F : ℝ → ℝ} (heq : ∀ t : ℝ, t < 1 → F t = f t)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Energy (dot F) (antiprism s) = Energy (dot f) (antiprism s) := by
  unfold Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hlt : ⟪antiprism s i, antiprism s j⟫ < 1 := by
    rw [antiprism_eq_explicit hs0.le]
    exact explicit_pair_lt_one hs0 hs1 hij
  rw [heq _ hlt]

lemma familyMin_of_eq_on_Iio {f F : ℝ → ℝ} (heq : ∀ t : ℝ, t < 1 → F t = f t)
    {q : ℝ} (hfam : FamilyMin f q) : FamilyMin F q := by
  refine ⟨hfam.1, fun s hs => ?_⟩
  have hq := hfam.1
  rw [energy_eq_of_eq_on_Iio heq hq.1 hq.2, energy_eq_of_eq_on_Iio heq hs.1 hs.2]
  exact hfam.2 s hs

/-- Derivatives of order at most `2` agree at a point where the functions agree
on a neighborhood. -/
lemma iteratedDeriv_eq_of_eq_on_Iio {f F : ℝ → ℝ} (heq : ∀ t : ℝ, t < 1 → F t = f t)
    {t : ℝ} (ht : t < 1) :
    ∀ k : ℕ, k ≤ 2 → iteratedDeriv k F t = iteratedDeriv k f t := by
  have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 t := isOpen_Iio.mem_nhds ht
  have hfe : F =ᶠ[𝓝 t] f := Filter.eventuallyEq_of_mem hmem heq
  intro k hk
  by_cases h0 : k = 0
  · subst k
    exact heq t ht
  by_cases h1 : k = 1
  · subst k
    rw [iteratedDeriv_one, iteratedDeriv_one]
    exact hfe.deriv_eq
  have h2 : k = 2 := by omega
  subst k
  have h1' : deriv F =ᶠ[𝓝 t] deriv f := hfe.deriv
  have h2' : deriv (deriv F) t = deriv (deriv f) t := h1'.deriv_eq
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one]
  exact h2'

end Sphere.Proofs.M819Work
