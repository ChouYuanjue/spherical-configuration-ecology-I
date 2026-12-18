import SphereWork.M574.Imports
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.ParityEdge
open Sphere.Work.M574.Limit

/-- The limiting remainder `R_a = 3/8 D_a^2 - A_a/2 - 1`. -/
def Rlim (A D : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  (3 / 8 : ℝ) * (D a) ^ 2 - (A a) / 2 - 1

/-- Bound of `parityP - 1/3` from bounds on `cubeA`, `cubeD`. -/
lemma abs_parityP_sub_third_le (X : Points 8) (a : Fin 3) {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : |cubeA X a| ≤ C * ε) (hD : |cubeD X a| ≤ C * Real.sqrt ε)
    (hCε : C * ε ≤ 1 / 8) (hCsqrt : C * Real.sqrt ε ≤ 1 / 8) :
    |parityP X a - 1 / 3| ≤ (5 * C ^ 2 + 3 * C + 4) * ε := by
  have hεnn : 0 ≤ ε := hε0.le
  have hsε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsε_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hεnn
  have h4 := four_parityP_sq X a
  have hΔ : (parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2 =
      cubeA X a / 3 + (cubeA X a) ^ 2 / 4 - (cubeD X a) ^ 2 / 4 := by
    nlinarith [h4]
  have hp0 : 0 ≤ parityP X a := parityP_nonneg X a
  have hden : (1 / 3 : ℝ) ≤ parityP X a + 1 / 3 := by linarith
  have hdiff : |parityP X a - 1 / 3| =
      |(parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2| / |parityP X a + 1 / 3| := by
    rw [← abs_div]
    congr 1
    field_simp
    ring
  rw [hdiff, abs_of_nonneg (by linarith : 0 ≤ parityP X a + 1 / 3)]
  have hnum : |(parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2| ≤
      C * ε / 3 + (C * ε) ^ 2 / 4 + (C * Real.sqrt ε) ^ 2 / 4 := by
    rw [hΔ]
    have h1 : |cubeA X a / 3| ≤ C * ε / 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact div_le_div_of_nonneg_right hA (by norm_num)
    have h2 : |(cubeA X a) ^ 2 / 4| ≤ (C * ε) ^ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA 2) (by norm_num)
    have h3 : |(cubeD X a) ^ 2 / 4| ≤ (C * Real.sqrt ε) ^ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hD 2) (by norm_num)
    calc |cubeA X a / 3 + (cubeA X a) ^ 2 / 4 - (cubeD X a) ^ 2 / 4|
        ≤ |cubeA X a / 3| + |(cubeA X a) ^ 2 / 4| + |(cubeD X a) ^ 2 / 4| := by
          have hb := abs_sub (cubeA X a / 3 + (cubeA X a) ^ 2 / 4)
            ((cubeD X a) ^ 2 / 4)
          have ha := abs_add_le (cubeA X a / 3) ((cubeA X a) ^ 2 / 4)
          linarith
      _ ≤ C * ε / 3 + (C * ε) ^ 2 / 4 + (C * Real.sqrt ε) ^ 2 / 4 := by
          linarith
  have hnum' : |(parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2| ≤
      (C + 3 * C ^ 2 / 2) * ε := by
    have hsqC : (C * ε) ^ 2 = C ^ 2 * ε ^ 2 := by ring
    have hsqD : (C * Real.sqrt ε) ^ 2 = C ^ 2 * ε := by
      rw [mul_pow, hsε_sq]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    have h4bound : (C * ε) ^ 2 / 4 + (C * Real.sqrt ε) ^ 2 / 4 ≤
        C ^ 2 * ε / 4 + C ^ 2 * ε / 4 := by
      rw [hsqC, hsqD]
      nlinarith [mul_nonneg hC2 hεnn, hε2]
    have htarget : C ^ 2 * ε / 4 + C ^ 2 * ε / 4 ≤
        (C + 3 * C ^ 2 / 2) * ε - C * ε / 3 := by
      field_simp
      nlinarith [hC, hεnn]
    linarith
  have hden' : (1 / 3 : ℝ) ≤ parityP X a + 1 / 3 := hden
  calc |(parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2| / (parityP X a + 1 / 3)
      ≤ |(parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2| / (1 / 3 : ℝ) := by
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden'
    _ = 3 * |(parityP X a) ^ 2 - (1 / 3 : ℝ) ^ 2| := by field_simp
    _ ≤ 3 * ((C + 3 * C ^ 2 / 2) * ε) := by linarith
    _ ≤ (5 * C ^ 2 + 3 * C + 4) * ε := by
        have hεnn : 0 ≤ ε := hε0.le
        have hcoef : 3 * (C + 3 * C ^ 2 / 2) ≤ 5 * C ^ 2 + 3 * C + 4 := by
          nlinarith [hC, sq_nonneg C]
        have hmul := mul_le_mul_of_nonneg_right hcoef hεnn
        calc 3 * ((C + 3 * C ^ 2 / 2) * ε) =
            (3 * (C + 3 * C ^ 2 / 2)) * ε := by ring
          _ ≤ (5 * C ^ 2 + 3 * C + 4) * ε := hmul

/-- Bound of `parityR (1/3-ε) X a`. -/
lemma abs_parityR_le (X : Points 8) (a : Fin 3) {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : |cubeA X a| ≤ C * ε) (hD : |cubeD X a| ≤ C * Real.sqrt ε)
    (hCε : C * ε ≤ 1 / 8) (hCsqrt : C * Real.sqrt ε ≤ 1 / 8) :
    |parityR (1 / 3 - ε) X a| ≤ (5 * C ^ 2 + 3 * C + 5) * ε := by
  unfold parityR
  have h1 := abs_parityP_sub_third_le X a hC hε0 hε1 hA hD hCε hCsqrt
  have h2 : 0 ≤ ε := hε0.le
  have htri : |1 / 3 - ε - parityP X a| ≤ |parityP X a - 1 / 3| + |ε| := by
    have h := abs_add_le (1 / 3 - parityP X a) (-ε)
    have heq : 1 / 3 - ε - parityP X a = (1 / 3 - parityP X a) + (-ε) := by ring
    rw [heq]
    have h' : |(1 / 3 - parityP X a) + (-ε)| ≤ |1 / 3 - parityP X a| + |-ε| := h
    rw [abs_neg, abs_sub_comm] at h'
    exact h'
  calc |1 / 3 - ε - parityP X a|
      ≤ |parityP X a - 1 / 3| + |ε| := htri
    _ = |parityP X a - 1 / 3| + ε := by rw [abs_of_nonneg h2]
    _ ≤ (5 * C ^ 2 + 3 * C + 4) * ε + ε := by linarith
    _ = (5 * C ^ 2 + 3 * C + 5) * ε := by ring

/-- Convergence of the scaled parity remainder from the scaling identity. -/
lemma parityR_tendsto
    (X : ℕ → Points 8) (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (A D : Fin 3 → ℝ)
    (hA : ∀ a : Fin 3,
      Tendsto (fun n => cubeA (X n) a / ε n) atTop (𝓝 (A a)))
    (hD : ∀ a : Fin 3,
      Tendsto (fun n => cubeD (X n) a / Real.sqrt (ε n)) atTop (𝓝 (D a)))
    {K : ℝ} (hK : ∀ᶠ n in atTop, ∀ a : Fin 3,
      |parityR (1 / 3 - ε n) (X n) a / ε n| ≤ K) :
    ∀ a : Fin 3,
      Tendsto (fun n => parityR (1 / 3 - ε n) (X n) a / ε n) atTop (𝓝 (Rlim A D a)) := by
  intro a
  let Rn : ℕ → ℝ := fun n => parityR (1 / 3 - ε n) (X n) a / ε n
  let An : ℕ → ℝ := fun n => cubeA (X n) a / ε n
  let Dn : ℕ → ℝ := fun n => cubeD (X n) a / Real.sqrt (ε n)
  let Fn : ℕ → ℝ := fun n => (3 / 8 : ℝ) * (Dn n) ^ 2 - An n / 2 - 1
  have hF : Tendsto Fn atTop (𝓝 (Rlim A D a)) := by
    have hDsq : Tendsto (fun n => (Dn n) ^ 2) atTop (𝓝 ((D a) ^ 2)) := (hD a).pow 2
    have hF' : Tendsto (fun n => (3 / 8 : ℝ) * (Dn n) ^ 2 - An n / 2 - 1) atTop
        (𝓝 ((3 / 8 : ℝ) * (D a) ^ 2 - A a / 2 - 1)) :=
      ((tendsto_const_nhds.mul hDsq).sub ((hA a).div_const 2)).sub tendsto_const_nhds
    simpa [Fn, Rlim] using hF'
  have hAev : ∀ᶠ n in atTop, |An n| ≤ |A a| + 1 := by
    have hb := (hA a).eventually (Metric.ball_mem_nhds (A a) zero_lt_one)
    filter_upwards [hb] with n hn
    have hn' : |An n - A a| < 1 := by
      simpa [Real.dist_eq] using hn
    have htri := abs_sub_abs_le_abs_sub (An n) (A a)
    linarith [abs_nonneg (A a), hn', htri]
  have hg : Tendsto (fun n => Rn n - Fn n) atTop (𝓝 0) := by
    have hEq : ∀ n, Rn n - Fn n =
        -((3 / 8 : ℝ) * ε n * ((An n) ^ 2 - 4 * (1 + Rn n) ^ 2)) := by
      intro n
      have hεn := hε0 n
      have hsq : (Real.sqrt (ε n)) ^ 2 = ε n := Real.sq_sqrt hεn.le
      have hrel : (Dn n) ^ 2 =
          (4 / 3 : ℝ) * (An n + 2 + 2 * Rn n) +
            ε n * ((An n) ^ 2 - 4 * (1 + Rn n) ^ 2) := by
        have hid := scaled_D_identity (X n) a hεn
        simpa [Dn, An, Rn, div_pow, hsq] using hid
      have hFn : Fn n = Rn n +
          (3 / 8 : ℝ) * ε n * ((An n) ^ 2 - 4 * (1 + Rn n) ^ 2) := by
        simp only [Fn]
        rw [hrel]
        ring
      rw [hFn]
      ring
    have hbound : ∀ᶠ n in atTop, |Rn n - Fn n| ≤ ε n * (32 * (|A a| + 1) ^ 2 + 32 * (1 + |K|) ^ 2 + 1) := by
      filter_upwards [hAev, hK] with n hAn hRn
      rw [hEq n, abs_neg]
      have h38 : |(3 / 8 : ℝ) * ε n| = (3 / 8) * ε n := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (hε0 n).le)]
      rw [abs_mul, h38]
      have hAn2 : (An n) ^ 2 ≤ (|A a| + 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hAn 2
      have hRnabs : |Rn n| ≤ |K| := le_trans (hRn a) (le_abs_self K)
      have hRn2 : (1 + Rn n) ^ 2 ≤ (1 + |K|) ^ 2 := by
        have h1 : |1 + Rn n| ≤ 1 + |Rn n| := by
          calc |1 + Rn n| ≤ |1| + |Rn n| := abs_add_le _ _
            _ = 1 + |Rn n| := by norm_num
        have h2 : 1 + |Rn n| ≤ 1 + |K| := by linarith
        have h3 : 0 ≤ 1 + |Rn n| := by linarith [abs_nonneg (Rn n)]
        have h4 : (1 + |Rn n|) ^ 2 ≤ (1 + |K|) ^ 2 :=
          pow_le_pow_left₀ h3 h2 2
        have h5 : |1 + Rn n| ^ 2 ≤ (1 + |Rn n|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h5
        linarith
      have hfac : |(An n) ^ 2 - 4 * (1 + Rn n) ^ 2| ≤
          (|A a| + 1) ^ 2 + 4 * (1 + |K|) ^ 2 := by
        have htri : |(An n) ^ 2 + -(4 * (1 + Rn n) ^ 2)| ≤
            |(An n) ^ 2| + |4 * (1 + Rn n) ^ 2| := by
          have h := abs_add_le ((An n) ^ 2) (-(4 * (1 + Rn n) ^ 2))
          rwa [abs_neg] at h
        calc |(An n) ^ 2 - 4 * (1 + Rn n) ^ 2|
            = |(An n) ^ 2 + -(4 * (1 + Rn n) ^ 2)| := by rw [sub_eq_add_neg]
          _ ≤ |(An n) ^ 2| + |4 * (1 + Rn n) ^ 2| := htri
          _ = (An n) ^ 2 + 4 * (1 + Rn n) ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
          _ ≤ (|A a| + 1) ^ 2 + 4 * (1 + |K|) ^ 2 := by linarith
      have hfac0 : 0 ≤ (|A a| + 1) ^ 2 + 4 * (1 + |K|) ^ 2 := by positivity
      have h38nn : 0 ≤ (3 / 8 : ℝ) * ε n :=
        mul_nonneg (by norm_num) (hε0 n).le
      calc (3 / 8 : ℝ) * ε n * |(An n) ^ 2 - 4 * (1 + Rn n) ^ 2|
          ≤ (3 / 8 : ℝ) * ε n * ((|A a| + 1) ^ 2 + 4 * (1 + |K|) ^ 2) :=
            mul_le_mul_of_nonneg_left hfac h38nn
        _ ≤ ε n * (32 * (|A a| + 1) ^ 2 + 32 * (1 + |K|) ^ 2 + 1) := by
            have hεnn : 0 ≤ ε n := (hε0 n).le
            nlinarith [hfac0, hεnn]
    have hlim : Tendsto (fun n => ε n * (32 * (|A a| + 1) ^ 2 + 32 * (1 + |K|) ^ 2 + 1))
        atTop (𝓝 0) := by
      simpa using hε.mul_const (32 * (|A a| + 1) ^ 2 + 32 * (1 + |K|) ^ 2 + 1)
    have habs : Tendsto (fun n => |Rn n - Fn n|) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) hbound hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hsum := hg.add hF
  simpa [Rn, Fn, An, Dn] using hsum

end Sphere.Work.M574
