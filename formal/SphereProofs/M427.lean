import SphereTasks.Part4
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private theorem power_tangent (z : ℝ) (hz : 0 ≤ z) (p k : ℕ)
    (hp : 0 < p) (hpk : p ≤ k) :
    1 + (k : ℝ) / p * (z ^ p - 1) ≤ z ^ k := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpk' : (p : ℝ) ≤ k := by exact_mod_cast hpk
  have hh : -1 ≤ z ^ p - 1 := by linarith [pow_nonneg hz p]
  have h := one_add_mul_self_le_rpow_one_add hh
    ((one_le_div hp').2 hpk')
  have hbase : 1 + (z ^ p - 1) = z ^ p := by ring
  have hexp : (p : ℝ) * ((k : ℝ) / p) = k := by field_simp
  rw [hbase, ← Real.rpow_natCast_mul hz, hexp, Real.rpow_natCast] at h
  exact h

theorem verifiedM427 (hM405 : M405) : M427 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hs : sqMin ≤ 1/3 := by
      unfold sqMin
      apply (div_le_iff₀ (by positivity)).2
      linarith
    have hmax : MaxLe qEight (1/3) :=
      ((hM405.2.2.2.2 (1/3) (by norm_num) (by norm_num)).2.2 hs).1
    have hunit := hM405.2.1.2
    intro p k hpk
    unfold normalizedJ shiftSum Energy dot
    simp_rw [Finset.mul_sum, ← mul_pow]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    have hupper := hmax i j (Finset.mem_filter.mp hj).2
    have habs := abs_real_inner_le_norm (qEight i) (qEight j)
    rw [hunit i, hunit j, mul_one] at habs
    have hlower := (abs_le.mp habs).1
    exact pow_le_pow_of_le_one (by linarith) (by linarith) hpk
  · intro m p k z hp hpk hz
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => power_tangent (z i) (hz i) p k hp hpk)
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] using h
  · intro m x y s D d hm hx h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ => h i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcancel (a : ℝ) : (m : ℝ) * (a / m) = a := by field_simp
    simp only [hcancel, sub_self, mul_zero, add_zero] at hsum
    linarith

end Sphere.Proofs
