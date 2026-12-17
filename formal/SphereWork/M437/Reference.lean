import SphereTasks.Part4

namespace Sphere.Proofs.M437Reference
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

/-- All four normalized antiprism bases have an elementary rational bound.
The estimate is slightly stronger than the one needed for twelve edges. -/
theorem J20_lt_nine (hM405 : M405) : normalizedJ 20 < 9 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs' : (4 : ℝ)/3 < Real.sqrt 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (2:ℝ) + 4/3 by positivity)]
  have hfrac : (0 : ℝ) ≤ 1/(2*Real.sqrt 2) := by positivity
  have hf : (1 : ℝ)/(2*Real.sqrt 2) ≤ 3/8 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hb : (3/4 : ℝ) * (1+(1/3 : ℝ)) = 1 := by norm_num
  have hb0 : (3/4 : ℝ) * (1+(2*(1/3 : ℝ)-1)) = 1/2 := by norm_num
  have hbp : (3/4 : ℝ) * (1+ (-(1/3 : ℝ)+(1-1/3)/Real.sqrt 2)) =
      1/2+1/(2*Real.sqrt 2) := by field_simp [hs.ne'] <;> ring
  have hbm : (3/4 : ℝ) * (1+ (-(1/3 : ℝ)-(1-1/3)/Real.sqrt 2)) =
      1/2-1/(2*Real.sqrt 2) := by field_simp [hs.ne'] <;> ring
  have hP : (1/2+1/(2*Real.sqrt 2))^20 ≤ ((7:ℝ)/8)^20 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hM : (1/2-1/(2*Real.sqrt 2))^20 ≤ ((1:ℝ)/2)^20 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hr := (hM405.2.2.2.2 (1/3) (by norm_num) (by norm_num)).2.1
    (fun t : ℝ => (1+t)^20)
  unfold normalizedJ shiftSum
  change (3/4 : ℝ)^20 * Energy (dot (fun t : ℝ => (1+t)^20)) (antiprism (1/3)) < 9
  rw [hr]
  unfold squareEnergy
  change (3/4 : ℝ)^20 *
    (8*(1+1/3)^20 + 4*(1+(2*(1/3)-1))^20 +
      8*(1+(-(1/3)+(1-1/3)/Real.sqrt 2))^20 +
      8*(1+(-(1/3)-(1-1/3)/Real.sqrt 2))^20) < 9
  calc
    _ = 8*((3/4 : ℝ)*(1+1/3))^20 + 4*((3/4 : ℝ)*(1+(2*(1/3)-1)))^20 +
        8*((3/4 : ℝ)*(1+(-(1/3)+(1-1/3)/Real.sqrt 2)))^20 +
        8*((3/4 : ℝ)*(1+(-(1/3)-(1-1/3)/Real.sqrt 2)))^20 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ 8 + 4*((1:ℝ)/2)^20 + 8*((7:ℝ)/8)^20 + 8*((1:ℝ)/2)^20 := by
          rw [hb, hb0, hbp, hbm, one_pow]; linarith
    _ < 9 := by norm_num

/-- A selected edge of height at least one half settles the high degrees
without needing to introduce azimuths in the degenerate polar case. -/
theorem tail_of_large_edge (hM405 : M405) (hM427 : M427) (X : Points 8) (z : ℝ)
    (hz : (9:ℝ)/8 ≤ z) (hsub : ∀ k : ℕ, z^k ≤ (3/4 : ℝ)^k * shiftSum X k)
    (k : ℕ) (hk : 20 ≤ k) : shiftSum qEight k < shiftSum X k := by
  have hsmall := J20_lt_nine hM405
  have hbig : (9:ℝ) < ((9:ℝ)/8)^20 := by norm_num
  have h1 : (1:ℝ) ≤ z := by linarith
  have h20 : ((9:ℝ)/8)^20 ≤ z^20 := pow_le_pow_left₀ (by norm_num) hz 20
  have hpow : z^20 ≤ z^k := pow_le_pow_right₀ h1 hk
  have H : normalizedJ k < (3/4:ℝ)^k * shiftSum X k :=
    (((hM427.1 hk).trans_lt hsmall).trans hbig).trans_le (h20.trans (hpow.trans (hsub k)))
  by_contra! h
  exact (not_le.mpr H) (mul_le_mul_of_nonneg_left h (by positivity))

end Sphere.Proofs.M437Reference
