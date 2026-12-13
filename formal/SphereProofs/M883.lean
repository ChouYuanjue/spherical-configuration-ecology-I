import SphereTasks.Part8D

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM883 : M883 := by
  intro m k x hx
  obtain ⟨hx0, hx1⟩ := hx
  have lower : expSum m x ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx0 _
  have upper := Real.exp_bound' hx0 hx1 (n := m + 1) (Nat.succ_pos m)
  have trunc_nonneg : 0 ≤ expSum m x := Finset.sum_nonneg fun j _ =>
    div_nonneg (pow_nonneg hx0 j) (Nat.cast_nonneg _)
  have tail : x^(m+1) * ((m+1 : ℕ) + 1 : ℝ) /
        ((m+1).factorial * (m+1 : ℕ) : ℝ) ≤ 2 / (m+1).factorial := by
    have hn : (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
    have hf : (0 : ℝ) < (m+1).factorial := by positivity
    apply (div_le_div_iff₀ (mul_pos hf (by linarith)) hf).2
    have hp := pow_le_one₀ hx0 hx1 (n := m+1)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ (m+1 : ℕ) + 1 by positivity)) hf.le,
      mul_le_mul_of_nonneg_right hn hf.le]
  have scaled : Real.exp ((2:ℝ)^k*x) = Real.exp x ^ (2^k : ℕ) := by
    simpa using Real.exp_nat_mul x (2^k)
  rw [scaled]
  exact ⟨pow_le_pow_left₀ trunc_nonneg lower _,
    pow_le_pow_left₀ (Real.exp_pos x).le (upper.trans (add_le_add_right tail (expSum m x))) _⟩

end Sphere.Proofs
