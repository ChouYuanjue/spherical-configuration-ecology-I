import SphereTasks.Part4
import Mathlib.Analysis.MeanInequalities

namespace Sphere.Proofs
open Sphere.Tasks
open scoped BigOperators

private theorem tangent_power (z r : ℝ) (hz : 0 ≤ z) (hr : 0 < r) (hr1 : r ≤ 1) :
    z - 1 + r ≤ r * z ^ (1/r) := by
  have hexp : 1 ≤ 1/r := (one_le_div₀ hr).2 hr1
  have hs : -1 ≤ z - 1 := by linarith
  have hbase := one_add_mul_self_le_rpow_one_add hs hexp
  have harg : 1 + (z - 1) = z := by ring
  rw [harg] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase hr.le
  have hsimp : r * (1 + 1/r * (z - 1)) = z - 1 + r := by
    field_simp
    ring
  rw [hsimp] at hmul
  exact hmul

private theorem holder_conjugate {a : ℕ} (ha : 1 < a) :
    ((a:ℝ)/((a:ℝ)-1)).HolderConjugate (a:ℝ) := by
  rw [Real.holderConjugate_iff]
  constructor
  · have haR : (1:ℝ) < (a:ℝ) := by exact_mod_cast ha
    have ha1 : 0 < (a:ℝ)-1 := by linarith
    rw [one_lt_div₀ ha1]
    linarith
  · have haR : (1:ℝ) < (a:ℝ) := by exact_mod_cast ha
    field_simp
    ring

set_option maxHeartbeats 2000000 in
theorem verifiedM430 : M430 := by
  intro m a k z w ha hak hw
  let r : ℝ := (a:ℝ)/k
  let p : ℝ := (a:ℝ)/((a:ℝ)-1)
  let B : ℝ := (∑ i, (w i)^p)^(1/p)
  have ha' : 1 < (a:ℝ) := by exact_mod_cast ha
  have hk : (a:ℝ) ≤ (k:ℝ) := by exact_mod_cast hak
  have haPos : (0:ℝ) < (a:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha)
  have hkPos : (0:ℝ) < (k:ℝ) := lt_of_lt_of_le haPos hk
  have hrpos : 0 < r := by dsimp [r]; exact div_pos haPos hkPos
  have hrle : r ≤ 1 := by dsimp [r]; exact (div_le_one hkPos).2 hk
  have hp : 1 < p := by
    dsimp [p]
    have ha1 : 0 < (a:ℝ)-1 := by linarith
    rw [one_lt_div₀ ha1]
    linarith
  have hqpos : 0 < 1/p := by positivity
  have hmain : (∑ i, w i*(z i-1+r)) ≤
      r * B * (∑ i, (z i)^k)^((1:ℝ)/a) := by
    calc
      _ ≤ r * ∑ i, w i * (z i)^(1/r) := by
        calc
          _ ≤ ∑ i, r * (w i * (z i)^(1/r)) := by
            apply Finset.sum_le_sum
            intro i _
            have hi := tangent_power (z i) r (hw i).1 hrpos hrle
            nlinarith [mul_le_mul_of_nonneg_left hi (hw i).2]
          _ = _ := by rw [Finset.mul_sum]
      _ ≤ r * ((∑ i, (w i)^p)^(1/p) * (∑ i, ((z i)^(1/r))^(a:ℝ))^(1/(a:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hrpos.le
        exact Real.inner_le_Lp_mul_Lq_of_nonneg
          (s := Finset.univ) (f := w) (g := fun i => (z i)^(1/r))
          (p := p) (q := (a:ℝ)) (by simpa [p] using holder_conjugate ha)
          (fun i _ => (hw i).2) (fun i _ => Real.rpow_nonneg (hw i).1 _)
      _ = _ := by
        have hsum : (∑ i, ((z i)^(1/r))^(a:ℝ)) = ∑ i, (z i)^k := by
          apply Finset.sum_congr rfl
          intro i _
          have hrid : (1/r) * (a:ℝ) = (k:ℝ) := by dsimp [r]; field_simp
          calc
            ((z i)^(1/r))^(a:ℝ) = (z i)^((1/r)*(a:ℝ)) := by
              rw [← Real.rpow_mul (hw i).1]
            _ = (z i)^k := by rw [hrid, Real.rpow_natCast]
        rw [hsum]
        have hroot : (1/(a:ℝ)) = (1:ℝ)/a := rfl
        rw [hroot]
        dsimp [B]
        ring
  refine ⟨hmain, ?_⟩
  intro hws hwz
  have hleft : r ≤ ∑ i, w i*(z i-1+r) := by
    have heq : (∑ i, w i*(z i-1+r)) =
        (∑ i, w i*z i) - (∑ i, w i) + r*(∑ i, w i) := by
      calc
        _ = ∑ i, (w i*z i - w i + w i*r) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
    rw [heq, hws]
    linarith [hwz]
  have hwp : 0 ≤ ∑ i, w i ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hw i).2 _
  have hnonneg : 0 ≤ B := by dsimp [B]; exact Real.rpow_nonneg hwp _
  have hresult : 1 ≤ B * (∑ i, z i^k)^((1:ℝ)/a) := by
    have := hleft.trans hmain
    nlinarith [hrpos]
  have hzsum : 0 ≤ ∑ i, z i^k := Finset.sum_nonneg fun i _ => pow_nonneg (hw i).1 _
  have hfactor : 0 ≤ (∑ i, z i^k)^((1:ℝ)/a) := Real.rpow_nonneg hzsum _
  have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hresult (by positivity : 0 ≤ (a:ℝ))
  have hmul : (B * (∑ i, z i^k)^((1:ℝ)/a))^(a:ℝ) = B^a * (∑ i, z i^k) := by
    rw [Real.mul_rpow hnonneg hfactor]
    rw [← Real.rpow_natCast B a]
    rw [← Real.rpow_mul hzsum]
    have hpowexp : ((1:ℝ)/a) * (a:ℝ) = 1 := by field_simp
    rw [hpowexp, Real.rpow_one, Real.rpow_natCast]
  rw [hmul] at hpow
  have hpInv : 1/p = ((a:ℝ)-1)/(a:ℝ) := by
    dsimp [p]
    field_simp
  simpa [B, hpInv] using hpow

end Sphere.Proofs
