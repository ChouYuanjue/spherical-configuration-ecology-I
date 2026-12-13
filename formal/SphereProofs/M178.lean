import SphereTasks.Part1TamAngles

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding

theorem verifiedM178 (hM170 : M170) : M178 := by
  intro t ht0 htq
  have hF : AngleFacts t := hM170 t ht0 htq
  have h1t : 0 < 1 + t := by linarith
  have harg_low : -1 < (t - 1) / (1 + t) := by
    rw [lt_div_iff₀ h1t]
    linarith
  have harg_high : (t - 1) / (1 + t) < 1 := by
    rw [div_lt_one h1t]
    linarith
  have hrhoRange : rho t ∈ Set.Ioo 0 Real.pi := by
    dsimp only [rho]
    constructor
    · rw [← Real.arccos_one]
      exact Real.strictAntiOn_arccos ⟨harg_low.le, harg_high.le⟩ ⟨by norm_num, by norm_num⟩ harg_high
    · rw [← Real.arccos_neg_one]
      exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨harg_low.le, harg_high.le⟩ harg_low
  have hcos_rho : Real.cos (rho t) = (t - 1) / (1 + t) := by
    dsimp only [rho]
    exact Real.cos_arccos harg_low.le harg_high.le
  have hfixed : adjacentAngle t (rho t) = rho t := by
    refine (hF.half (rho t) (rho t) hrhoRange hrhoRange).mp ?_
    have hr0 : 0 < rho t / 2 := by linarith [hrhoRange.1]
    have hrp : rho t / 2 < Real.pi / 2 := by linarith [hrhoRange.2]
    have hs : 0 < Real.sin (rho t / 2) := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)
    have hc : 0 < Real.cos (rho t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hr0, Real.pi_pos], hrp⟩
    have h2 : 2 * (rho t / 2) = rho t := by ring
    have hcos_dbl : Real.cos (rho t) = 2 * Real.cos (rho t / 2) ^ 2 - 1 := by
      simpa [h2] using Real.cos_two_mul (rho t / 2)
    have hsc : Real.sin (rho t / 2) ^ 2 + Real.cos (rho t / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (rho t / 2)
    have hsin_sq : 2 * Real.sin (rho t / 2) ^ 2 = 2 / (1 + t) := by
      have h1 : 2 * Real.sin (rho t / 2) ^ 2 = 1 - Real.cos (rho t) := by linarith
      rw [h1, hcos_rho]
      field_simp
      ring
    have hcos_sq : 2 * Real.cos (rho t / 2) ^ 2 = 2 * t / (1 + t) := by
      have h1 : 2 * Real.cos (rho t / 2) ^ 2 = 1 + Real.cos (rho t) := by linarith
      rw [h1, hcos_rho]
      field_simp
      ring
    dsimp only [halfCot]
    have hmul_sq : (Real.cos (rho t / 2) / Real.sin (rho t / 2)) *
        (Real.cos (rho t / 2) / Real.sin (rho t / 2)) =
        (2 * Real.cos (rho t / 2) ^ 2) / (2 * Real.sin (rho t / 2) ^ 2) := by
      field_simp
    rw [hmul_sq, hcos_sq, hsin_sq]
    field_simp
  have hbeta_ioo : beta t ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (by linarith [hF.range.1, Real.pi_pos]) hF.betaRange.1,
     lt_trans hF.betaRange.2 (by linarith [hF.range.2])⟩
  have hcos_beta : Real.cos (beta t) = 4 * (t / (1 + t)) ^ 3 - 3 * (t / (1 + t)) := by
    dsimp only [beta]
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero,
        Real.cos_three_mul, hF.cosine]
  have hcq : 7 * codeQ ^ 2 + 2 * codeQ = 1 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : 1 + 2 * Real.sqrt 2 ≠ 0 := by positivity
    dsimp only [codeQ]
    field_simp
    nlinarith
  have hdiff : Real.cos (beta t) - Real.cos (rho t) =
      (codeQ - t) * (7 * codeQ + 7 * t + 2) / (1 + t) ^ 3 := by
    rw [hcos_beta, hcos_rho]
    have hnum : (codeQ - t) * (7 * codeQ + 7 * t + 2) = 1 - 2 * t - 7 * t ^ 2 := by
      calc
        (codeQ - t) * (7 * codeQ + 7 * t + 2) = (7 * codeQ ^ 2 + 2 * codeQ) - 2 * t - 7 * t ^ 2 := by ring
        _ = 1 - 2 * t - 7 * t ^ 2 := by rw [hcq]
    rw [hnum]
    field_simp
    ring
  have hcq_pos : 0 < codeQ := by
    dsimp only [codeQ]
    positivity
  have hfac_pos : 0 < 7 * codeQ + 7 * t + 2 := by linarith
  have hden3_pos : 0 < (1 + t) ^ 3 := by positivity
  have hcos_le : Real.cos (rho t) ≤ Real.cos (beta t) := by
    have h0 : 0 ≤ (codeQ - t) * (7 * codeQ + 7 * t + 2) / (1 + t) ^ 3 :=
      div_nonneg (mul_nonneg (by linarith) hfac_pos.le) hden3_pos.le
    linarith
  have hleRho : beta t ≤ rho t := by
    by_contra hgt
    rw [not_le] at hgt
    have hlt := Real.strictAntiOn_cos ⟨hrhoRange.1.le, hrhoRange.2.le⟩
      ⟨hbeta_ioo.1.le, hbeta_ioo.2.le⟩ hgt
    linarith
  have hrhoEq : beta t = rho t ↔ t = codeQ := by
    constructor
    · intro heq
      have hce : Real.cos (beta t) = Real.cos (rho t) := congrArg Real.cos heq
      have hnum0 : (codeQ - t) * (7 * codeQ + 7 * t + 2) = 0 := by
        have hd0 : (codeQ - t) * (7 * codeQ + 7 * t + 2) / (1 + t) ^ 3 = 0 := by linarith
        exact (div_eq_zero_iff.mp hd0).resolve_right hden3_pos.ne'
      have hqt0 : codeQ - t = 0 := (mul_eq_zero.mp hnum0).resolve_right hfac_pos.ne'
      linarith
    · intro hteq
      have hce : Real.cos (beta t) = Real.cos (rho t) := by
        have h0 : (codeQ - t) * (7 * codeQ + 7 * t + 2) / (1 + t) ^ 3 = 0 := by
          rw [hteq]
          simp
        linarith [hdiff, h0]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Real.strictAntiOn_cos ⟨hbeta_ioo.1.le, hbeta_ioo.2.le⟩
          ⟨hrhoRange.1.le, hrhoRange.2.le⟩ hlt
        linarith
      · have := Real.strictAntiOn_cos ⟨hrhoRange.1.le, hrhoRange.2.le⟩
          ⟨hbeta_ioo.1.le, hbeta_ioo.2.le⟩ hgt
        linarith
  have hleImage : beta t ≤ adjacentAngle t (beta t) := by
    have hmono := hF.anti.antitoneOn hbeta_ioo hrhoRange hleRho
    rw [hfixed] at hmono
    exact hleRho.trans hmono
  have himageEq : adjacentAngle t (beta t) = beta t ↔ t = codeQ := by
    constructor
    · intro heq
      have hmono := hF.anti.antitoneOn hbeta_ioo hrhoRange hleRho
      rw [hfixed, heq] at hmono
      exact hrhoEq.mp (le_antisymm hleRho hmono)
    · intro hteq
      rw [hrhoEq.mpr hteq, hfixed]
  have hupper : 57 / 250 < t → rho t < 3 * Real.pi / 4 := by
    intro h57
    have h3pi4_mem : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos_3pi4 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_four]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlin : 2 - 2 * t < (1 + t) * Real.sqrt 2 := by
      have hconst : (386 : ℝ) < 307 * Real.sqrt 2 := by nlinarith
      nlinarith
    have hcos_lt : Real.cos (3 * Real.pi / 4) < Real.cos (rho t) := by
      rw [hcos_3pi4, hcos_rho, lt_div_iff₀ h1t]
      linarith
    by_contra hge
    rw [not_lt] at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hcos_lt
      exact lt_irrefl _ hcos_lt
    · have := Real.strictAntiOn_cos h3pi4_mem ⟨hrhoRange.1.le, hrhoRange.2.le⟩ hlt
      linarith
  exact ⟨hrhoRange, hfixed, hleRho, hrhoEq, hleImage, himageEq, hupper⟩

end Sphere.Proofs
