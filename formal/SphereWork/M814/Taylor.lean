import SphereTasks.Part4
import SphereTasks.Part8AB
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Sphere.Work.M814
open Sphere.Tasks

lemma truncation_compare (h₁ : M812) (h₂ : M813) {v : ℝ} (hv : arcRange v) (u : ℝ) :
    truncSq (designArc 0) u ≤ truncSq (designArc v) u := by
  by_cases h : v ≤ 1/50
  · exact h₁ v ⟨hv.1, h⟩ u
  · exact h₂ v ⟨le_of_not_ge h, hv.2⟩ u

lemma signed_taylor_nonneg (hTaylor : M403) {m : ℕ} (b t : Fin m → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (-1 : ℝ) 1)
    (hcancel : ∀ j ∈ Finset.range 3, (∑ i, b i * (t i - (-1))^j) = 0)
    (htrunc : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ truncPower b t 2 u)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ iteratedDeriv 3 f u) :
    0 ≤ ∑ i, b i * f (t i) := by
  have h := hTaylor m 2 b t (-1) 1 f (by decide) (by norm_num) ht hf
  change (∑ i, b i * f (t i)) =
    (∑ j ∈ Finset.range 3, iteratedDeriv j f (-1) / (j.factorial : ℝ) *
        (∑ i, b i * (t i - (-1))^j)) +
    (∫ u in Set.Icc (-1 : ℝ) 1, iteratedDeriv 3 f u * truncPower b t 2 u) /
      ((2 : ℕ).factorial : ℝ) at h
  rw [h, Finset.sum_eq_zero (fun i hi => by rw [hcancel i hi, mul_zero]), zero_add]
  exact div_nonneg (setIntegral_nonneg measurableSet_Icc fun u hu =>
    mul_nonneg (hd u hu) (htrunc u hu)) (by positivity)

end Sphere.Work.M814
