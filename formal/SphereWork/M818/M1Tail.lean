import SphereWork.M818.M1Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818M2

namespace Sphere.Proofs.M818M1

lemma rr_ge_seven_tenths : (7 : ℝ) / 10 ≤ rr := by
  unfold rr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

lemma rr_le_71_100 : rr ≤ (71 : ℝ) / 100 := by
  unfold rr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

lemma rr_pos : 0 < rr := by
  unfold rr
  positivity

lemma sqMin_eq_rr_div : sqMin = rr / (2 + rr) := by
  unfold sqMin rr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) + 2 * Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) + Real.sqrt 2 / 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  nlinarith [hs]

lemma rr_ge_705_1000 : (705 : ℝ) / 1000 ≤ rr := by
  unfold rr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

lemma sqMin_gt_13_50 : (13 : ℝ) / 50 < sqMin := by
  rw [sqMin_eq_rr_div]
  have h1 := rr_ge_705_1000
  have h2 := rr_le_71_100
  have hden : 0 < 2 + rr := by linarith
  rw [lt_div_iff₀ hden]
  nlinarith

lemma sqMin_cross : (1 - sqMin) * rr = 2 * sqMin := by
  rw [sqMin_eq_rr_div]
  have hden : 2 + rr ≠ 0 := by linarith [rr_ge_seven_tenths]
  field_simp [hden]
  unfold rr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Elementary positivity of the frequency-one monomial block for `n ≥ 10`. -/
lemma tail_block_pos
    (q : ℝ) (n : ℕ) (hq13 : (13 : ℝ) / 50 ≤ q) (hsqmin : sqMin < q) (hqle : q ≤ 1 / 3) (hn : 10 ≤ n) :
    let R : ℝ := 1 - q
    let Δ : ℝ := 2 * q + rr * (1 - q)
    let sb : ℝ := (3 * q + rr * (1 - q) - 1) / Δ
    let sc : ℝ := 2 * rr * (1 - q) / Δ
    let a : ℝ := n / Δ
    let B : ℝ := sb ^ n
    let C : ℝ := sc ^ n
    let c : ℝ := a * sc ^ (n - 1)
    let X : ℝ := -2 + 3 * C + R * (2 * a + (1 - rr) * c)
    let Y : ℝ := -2 + C * (3 + 4 * rr - 4 * rr / q) +
      R * (2 * a + (5 + 7 * rr) * c)
    let Z : ℝ := -4 - 2 * B + (1 + 2 * rr) * C + R * (2 * a - (1 + rr) * c)
    0 < X ∧ 0 < X * Y - Z ^ 2 := by
  intro R Δ sb sc a B C c X Y Z
  have hqpos : 0 < q := by linarith
  have hR_ge : (2 : ℝ) / 3 ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hrrn : 0 ≤ rr := le_of_lt rr_pos
  have hrr_ge := rr_ge_seven_tenths
  have hrr_le := rr_le_71_100
  -- Delta bounds
  have hΔ_le : Δ ≤ 6 / 5 := by
    dsimp [Δ]
    -- 2q + rr(1-q) = q(2-rr)+rr ≤ (1/3)(2-rr)+rr
    have hcoef : 0 ≤ 2 - rr := by linarith [hrr_le]
    have hmul : q * (2 - rr) ≤ (1 / 3) * (2 - rr) :=
      mul_le_mul_of_nonneg_right hqle hcoef
    nlinarith [hmul, hrr_le]
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]
    have hR_ge' : 2 / 3 ≤ 1 - q := by linarith
    have hmul : (7 / 10) * (2 / 3) ≤ rr * (1 - q) :=
      mul_le_mul hrr_ge hR_ge' (by norm_num) hrrn
    nlinarith [hmul, hq13]
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_ge : (25 : ℝ) / 3 ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ hΔ_pos]
    nlinarith [hnR, hΔ_le]
  have ha_nonneg : 0 ≤ a := by linarith
  have hRa_ge : (50 : ℝ) / 9 ≤ R * a := by
    have h := mul_le_mul hR_ge ha_ge (by norm_num) (by linarith [hR_ge])
    nlinarith [h]
  -- sb bounds
  have hsb_nonneg : 0 ≤ sb := by
    dsimp [sb]
    apply div_nonneg _ hΔ_pos.le
    have hR_ge' : 2 / 3 ≤ 1 - q := by linarith
    have hmul : (7 / 10) * (2 / 3) ≤ rr * (1 - q) :=
      mul_le_mul hrr_ge hR_ge' (by norm_num) hrrn
    nlinarith [hmul, hq13]
  have hsb_le : sb ≤ 21 / 50 := by
    dsimp [sb]
    rw [div_le_iff₀ hΔ_pos]
    have hcoef : 0 ≤ 108 - 29 * rr := by nlinarith [hrr_le]
    have hqcoef : q * (108 - 29 * rr) ≤ (1 / 3) * (108 - 29 * rr) :=
      mul_le_mul_of_nonneg_right hqle hcoef
    have h1 : 29 * rr * (1 - q) = 29 * rr - 29 * rr * q := by ring
    nlinarith [hqcoef, hrr_le]
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]; exact pow_nonneg hsb_nonneg n
  have hB_le : B ≤ 1 / 500 := by
    dsimp [B]
    have h1 : sb ^ n ≤ (21 / 50 : ℝ) ^ n :=
      pow_le_pow_left₀ hsb_nonneg hsb_le n
    have h2 : (21 / 50 : ℝ) ^ n ≤ (21 / 50 : ℝ) ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h3 : ((21 : ℝ) / 50) ^ 10 ≤ 1 / 500 := by norm_num
    linarith
  -- sc bounds
  have hrrR_le : rr * (1 - q) ≤ 2 * q := by
    have hsq := sqMin_cross
    have hqgt : sqMin < q := hsqmin
    have hRle' : 1 - q ≤ 1 - sqMin := by linarith
    have hm := mul_le_mul_of_nonneg_left hRle' hrrn
    nlinarith [hm, hsq, hqgt]
  have hsc_nonneg : 0 ≤ sc := by
    dsimp [sc]
    apply div_nonneg
    · positivity
    · exact hΔ_pos.le
  have hsc_le_one : sc ≤ 1 := by
    dsimp [sc]
    rw [div_le_one hΔ_pos]
    dsimp [Δ]
    nlinarith [hrrR_le]
  have hC_nonneg : 0 ≤ C := by dsimp [C]; exact pow_nonneg hsc_nonneg n
  have hC_le_one : C ≤ 1 := by
    dsimp [C]; exact pow_le_one₀ hsc_nonneg hsc_le_one
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]; exact mul_nonneg ha_nonneg (pow_nonneg hsc_nonneg (n - 1))
  have hc_le_a : c ≤ a := by
    dsimp [c]
    have h1 : sc ^ (n - 1) ≤ 1 := pow_le_one₀ hsc_nonneg hsc_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 ha_nonneg]
  have haC_le_c : a * C ≤ c := by
    dsimp [c, C]
    have hn1 : n = (n - 1) + 1 := by omega
    rw [hn1, pow_succ]
    have hpow_nn : 0 ≤ sc ^ (n - 1) := pow_nonneg hsc_nonneg (n - 1)
    have h1 : sc ^ (n - 1) * sc ≤ sc ^ (n - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hsc_le_one hpow_nn]
    exact mul_le_mul_of_nonneg_left h1 ha_nonneg
  -- X lower bound
  have hX_lower : 2 * R * a - 2 ≤ X := by
    dsimp [X]
    have hcpart : 0 ≤ R * (1 - rr) * c := by
      apply mul_nonneg (mul_nonneg hR_pos.le (by linarith [hrr_le]))
      exact hc_nonneg
    nlinarith [hC_nonneg, hcpart]
  -- Y lower bound
  have h4rq_le : 4 * rr / q ≤ 11 := by
    rw [div_le_iff₀ hqpos]
    nlinarith [hrr_le, hq13]
  have hY_lower : 2 * R * a - 2 ≤ Y := by
    dsimp [Y]
    have hcoef : 0 ≤ (3 + 4 * rr - 4 * rr / q) + R * (5 + 7 * rr) * a := by
      have h5 : (99 : ℝ) / 10 ≤ 5 + 7 * rr := by linarith [hrr_ge]
      have hprod : ((99 : ℝ) / 10) * (50 / 9) ≤ (5 + 7 * rr) * (R * a) :=
        mul_le_mul h5 hRa_ge (by norm_num) (by positivity)
      nlinarith [h4rq_le, hprod, hrr_ge]
    have hCterm : 0 ≤ C * ((3 + 4 * rr - 4 * rr / q) + R * (5 + 7 * rr) * a) :=
      mul_nonneg hC_nonneg hcoef
    have hcpart : 0 ≤ R * (5 + 7 * rr) * (c - a * C) := by
      apply mul_nonneg
      · positivity
      · linarith [haC_le_c]
    nlinarith [hCterm, hcpart]
  -- Z bounds
  have hZ_upper : Z ≤ 2 * R * a - 4 := by
    dsimp [Z]
    have hcoef : (1 + 2 * rr) - R * (1 + rr) * a ≤ 0 := by
      have h17 : (17 : ℝ) / 10 ≤ 1 + rr := by linarith [hrr_ge]
      have hprod : ((17 : ℝ) / 10) * (50 / 9) ≤ (1 + rr) * (R * a) :=
        mul_le_mul h17 hRa_ge (by norm_num) (by positivity)
      nlinarith [hrr_le, hprod]
    have hCterm : C * ((1 + 2 * rr) - R * (1 + rr) * a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hC_nonneg hcoef
    have hcpart : R * (1 + rr) * c ≥ R * (1 + rr) * (a * C) := by
      apply mul_le_mul_of_nonneg_left haC_le_c (by positivity)
    have hBterm : -2 * B ≤ 0 := by nlinarith [hB_nonneg]
    nlinarith [hCterm, hcpart, hBterm]
  have hZ_lower : -(2 * R * a - 4) ≤ Z := by
    dsimp [Z]
    have hcpart : R * (1 + rr) * c ≤ R * (1 + rr) * a := by
      apply mul_le_mul_of_nonneg_left hc_le_a (by positivity)
    have hcoef : (229 : ℝ) / 100 ≤ 3 - rr := by linarith [hrr_le]
    have hprod : ((229 : ℝ) / 100) * (50 / 9) ≤ (3 - rr) * (R * a) :=
      mul_le_mul hcoef hRa_ge (by norm_num) (by positivity)
    have hB2 : 2 * B ≤ 1 / 250 := by nlinarith [hB_le]
    have : (8 : ℝ) + 2 * B ≤ (3 - rr) * (R * a) := by nlinarith [hprod, hB2]
    have hC_nonneg' : 0 ≤ (1 + 2 * rr) * C := by positivity
    nlinarith [hcpart, this, hC_nonneg', hrr_le]
  have hXpos : 0 < X := by linarith [hX_lower, hRa_ge]
  have hYpos : 0 < Y := by linarith [hY_lower, hRa_ge]
  have hZsq : Z ^ 2 ≤ (2 * R * a - 4) ^ 2 := by
    have h1 : 0 ≤ (2 * R * a - 4) - Z := by linarith [hZ_upper]
    have h2 : 0 ≤ (2 * R * a - 4) + Z := by linarith [hZ_lower]
    nlinarith [mul_nonneg h1 h2]
  have hXYge : (2 * R * a - 2) * (2 * R * a - 2) ≤ X * Y := by
    have hnn : 0 ≤ 2 * R * a - 2 := by linarith [hRa_ge]
    exact mul_le_mul hX_lower hY_lower hnn (by linarith [hX_lower, hRa_ge])
  refine ⟨hXpos, ?_⟩
  nlinarith [hXYge, hZsq, hRa_ge]

end Sphere.Proofs.M818M1
