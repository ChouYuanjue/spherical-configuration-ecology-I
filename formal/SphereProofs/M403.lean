import SphereTasks.Part4
import Mathlib.Analysis.Calculus.Taylor

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma truncate_integral (r : ℕ) (hr : 1 ≤ r) (f : ℝ → ℝ) (hf : Continuous f)
    (l x u : ℝ) (hlx : l ≤ x) (hxu : x ≤ u) :
    (∫ w in Set.Icc l u, f w * (max 0 (x-w))^r) = ∫ w in l..x, f w * (x-w)^r := by
  have hc : Continuous (fun w : ℝ => f w * (max 0 (x-w))^r) := by fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable l x) (hc.intervalIntegrable x u)
  have htail : (∫ w in x..u, f w * (max 0 (x-w))^r) = 0 := by
    calc
      _ = ∫ _ in x..u, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hxu]
        intro w hw
        dsimp only
        have hh : max 0 (x-w) = 0 := max_eq_left (by linarith [hw.1])
        rw [hh, zero_pow (by omega), mul_zero]
      _ = 0 := by simp
  have hleft : (∫ w in l..x, f w * (max 0 (x-w))^r) = ∫ w in l..x, f w * (x-w)^r := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hlx]
    intro w hw
    dsimp only
    rw [max_eq_right (by linarith [hw.2])]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_trans hlx hxu), ← hadd, htail, add_zero, hleft]

private lemma taylor_node (r : ℕ) (hr : 1 ≤ r) (f : ℝ → ℝ) (hf : ContDiff ℝ (r+1 : ℕ) f)
    (l x u : ℝ) (hlx : l ≤ x) (hxu : x ≤ u) :
    f x = (∑ j ∈ Finset.range (r+1), iteratedDeriv j f l / (j.factorial : ℝ) * (x-l)^j) +
      (∫ w in Set.Icc l u, iteratedDeriv (r+1) f w * (max 0 (x-w))^r)/(r.factorial : ℝ) := by
  classical
  have hc : Continuous (iteratedDeriv (r+1) f) := hf.continuous_iteratedDeriv (r+1) (by norm_num)
  rw [truncate_integral r hr _ hc l x u hlx hxu]
  by_cases heq : x = l
  · subst x
    simp only [intervalIntegral.integral_same, zero_div, add_zero, sub_self]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      simp [zero_pow hj0]
    · intro h
      simp at h
  · have hlt : l < x := lt_of_le_of_ne hlx (Ne.symm heq)
    have hu : UniqueDiffOn ℝ (Set.uIcc l x) := uniqueDiffOn_uIcc (Ne.symm heq)
    have hTaylor := taylor_integral_remainder (f := f) (x := x) (x₀ := l) (n := r) hf.contDiffOn
    have heval : taylorWithinEval f r (Set.uIcc l x) l x =
        ∑ j ∈ Finset.range (r+1), iteratedDeriv j f l / (j.factorial : ℝ) * (x-l)^j := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ r+1 := by have := Finset.mem_range.mp hj; omega
      rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by exact_mod_cast hjle)).contDiffAt) (Set.left_mem_uIcc)]
      simp only [smul_eq_mul, div_eq_mul_inv]
      ring
    have hint : (∫ w in l..x, ((x-w)^r / (r.factorial : ℝ)) • iteratedDerivWithin (r+1) f (Set.uIcc l x) w) =
        (∫ w in l..x, iteratedDeriv (r+1) f w * (x-w)^r)/(r.factorial : ℝ) := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro w hw
      dsimp only
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hw]
      simp only [smul_eq_mul]
      ring
    rw [heval, hint] at hTaylor
    linarith

theorem verifiedM403 : M403 := by
  classical
  intro m r b t l u f hr hlu ht hf
  have hc : Continuous (iteratedDeriv (r+1) f) := hf.continuous_iteratedDeriv (r+1) (by norm_num)
  let R : Fin m → ℝ := fun i => ∫ w in Set.Icc l u, iteratedDeriv (r+1) f w * (max 0 (t i-w))^r
  have hint : (∫ w in Set.Icc l u, iteratedDeriv (r+1) f w * truncPower b t r w) = ∑ i, b i * R i := by
    unfold truncPower
    have hfun : (fun w => iteratedDeriv (r+1) f w * ∑ i, b i * (max 0 (t i-w))^r) =
        (fun w => ∑ i, b i * (iteratedDeriv (r+1) f w * (max 0 (t i-w))^r)) := by
      funext w
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      exact MeasureTheory.integral_const_mul (b i) _
    · intro i hi
      have hci : Continuous (fun w => b i * (iteratedDeriv (r+1) f w * (max 0 (t i-w))^r)) := by fun_prop
      exact hci.continuousOn.integrableOn_compact isCompact_Icc
  have hpoly : (∑ i, b i * (∑ j ∈ Finset.range (r+1), iteratedDeriv j f l / (j.factorial : ℝ) * (t i-l)^j)) =
      ∑ j ∈ Finset.range (r+1), iteratedDeriv j f l / (j.factorial : ℝ) * (∑ i, b i*(t i-l)^j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsum : (∑ i, b i * f (t i)) =
      (∑ i, b i * (∑ j ∈ Finset.range (r+1), iteratedDeriv j f l / (j.factorial : ℝ) * (t i-l)^j)) +
      (∑ i, b i * R i / (r.factorial : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [taylor_node r hr f hf l (t i) u (ht i).1 (ht i).2]
    dsimp [R]
    ring
  rw [hint]
  rw [← Finset.sum_div] at hsum
  rw [hpoly] at hsum
  exact hsum

end Sphere.Proofs
