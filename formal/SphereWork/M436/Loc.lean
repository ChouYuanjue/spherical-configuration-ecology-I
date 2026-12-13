import SphereWork.M436.Core

namespace Sphere.Work.M436

lemma one_add_pow20_loc {z : ℝ} (hz : -(1 / 200 : ℝ) ≤ z) (_hz2 : z ≤ 1 / 200) :
    1 + 20 * z + 184 * z ^ 2 ≤ (1 + z) ^ 20 := by
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz4 : 0 ≤ z ^ 4 := by positivity
  have h5z : 0 ≤ 5 + z := by linarith only [hz]
  have hz3 : -(1 / 20 : ℝ) * z ^ 2 ≤ 10 * z ^ 3 := by nlinarith only [hz, hz2]
  have hz5 : 0 ≤ z ^ 4 * (5 + z) := mul_nonneg hz4 h5z
  set q5 : ℝ := 1 + 5 * z + (99 / 10 : ℝ) * z ^ 2
  have hq5_eq : (1 + z) ^ 5 - q5 = (1 / 20 : ℝ) * z ^ 2 + (10 * z ^ 3 + (1 / 20 : ℝ) * z ^ 2) + z ^ 4 * (5 + z) := by
    simp only [q5]; ring
  have h5_bd : q5 ≤ (1 + z) ^ 5 := by
    have ha : 0 ≤ (1 / 20 : ℝ) * z ^ 2 := by positivity
    have hb : 0 ≤ 10 * z ^ 3 + (1 / 20 : ℝ) * z ^ 2 := by linarith only [hz3]
    linarith only [hq5_eq, ha, hb, hz5]
  have hq5_nn : 0 ≤ q5 := by
    have : 0 ≤ 1 + 5 * z := by linarith only [hz]
    have : 0 ≤ (99 / 10 : ℝ) * z ^ 2 := by positivity
    simp only [q5]; linarith
  have h10_sq : q5 ^ 2 ≤ (1 + z) ^ 10 := by
    rw [show (1 + z) ^ 10 = ((1 + z) ^ 5) ^ 2 from by ring]
    nlinarith only [h5_bd, hq5_nn]
  set q10 : ℝ := 1 + 10 * z + (443 / 10 : ℝ) * z ^ 2
  have hq10_eq : q5 ^ 2 - q10 = z ^ 2 * (1 / 2 + 99 * z) + (9801 / 100 : ℝ) * z ^ 4 := by
    simp only [q5, q10]; ring
  have h99 : 0 ≤ 1 / 2 + 99 * z := by linarith only [hz]
  have h10_bd : q10 ≤ (1 + z) ^ 10 := by
    have ha : 0 ≤ z ^ 2 * (1 / 2 + 99 * z) := mul_nonneg hz2 h99
    have hb : 0 ≤ (9801 / 100 : ℝ) * z ^ 4 := by positivity
    linarith only [h10_sq, hq10_eq, ha, hb]
  have hq10_nn : 0 ≤ q10 := by
    have : 0 ≤ 1 + 10 * z := by linarith only [hz]
    have : 0 ≤ (443 / 10 : ℝ) * z ^ 2 := by positivity
    simp only [q10]; linarith
  have h20_sq : q10 ^ 2 ≤ (1 + z) ^ 20 := by
    rw [show (1 + z) ^ 20 = ((1 + z) ^ 10) ^ 2 from by ring]
    nlinarith only [h10_bd, hq10_nn]
  have h20_eq : q10 ^ 2 - (1 + 20 * z + 184 * z ^ 2) =
      z ^ 2 * (23 / 5 + 886 * z) + (196249 / 100 : ℝ) * z ^ 4 := by
    simp only [q10]; ring
  have h886 : 0 ≤ 23 / 5 + 886 * z := by linarith only [hz]
  have ha : 0 ≤ z ^ 2 * (23 / 5 + 886 * z) := mul_nonneg hz2 h886
  have hb : 0 ≤ (196249 / 100 : ℝ) * z ^ 4 := by positivity
  linarith only [h20_sq, h20_eq, ha, hb]

lemma cos_ge_one_sub_sq_div_two (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h1 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t from by ring] at this
    nlinarith only [this, Real.cos_sq_add_sin_sq (t / 2)]
  have h2 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have h3 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := sq_le_sq.mpr h2
  have h4 : 2 * (t / 2) ^ 2 = t ^ 2 / 2 := by ring
  linarith only [h1, h3, h4]

lemma sin_le_add_sq_small {t : ℝ} (ht : |t| ≤ 1 / 190) :
    Real.sin t ≤ t + t ^ 2 / 1000 := by
  by_cases h0 : 0 ≤ t
  · have hsin : Real.sin t ≤ t := Real.sin_le h0
    have hsq : 0 ≤ t ^ 2 / 1000 := by positivity
    linarith only [hsin, hsq]
  · have h0' : 0 ≤ -t := by linarith only [h0]
    have ht_lo : -(1 / 190 : ℝ) ≤ t := (abs_le.mp ht).1
    have hut : -t ≤ 1 / 190 := by linarith only [ht_lo]
    have hs := (taylor_trig_bounds 0).2.2.2 (-t) h0'
    simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    norm_num [Nat.factorial] at hs
    have hrem : (-t) ^ 3 / 6 ≤ t ^ 2 / 1000 := by
      have : (-t) ^ 2 = t ^ 2 := by ring
      nlinarith only [h0', hut, this]
    linarith only [hs, hrem]

private lemma loc_quad_arith {da dx zU zV p s : ℝ}
    (hda : |da| ≤ 1 / 600) (hdx : |dx| ≤ 1 / 600)
    (hp_lo : 31415 / 10000 ≤ p) (hp_hi : p ≤ 31416 / 10000)
    (hs_lo : 1732 / 1000 ≤ s) (hs_hi : s ≤ 1733 / 1000)
    (hs_sq : s * s = 3)
    (hzU_eq : zU = 3 * da / 4)
    (hzV_lb : -3 / 4 * da - (s / 3) * p * dx - 2 * da ^ 2 - 4 * dx ^ 2 ≤ zV) :
    0 ≤ (1 + 20 * zU + 184 * zU ^ 2) + (1 + 20 * zV + 184 * zV ^ 2) + 20 * p / s * dx - 2 := by
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hs_pos : 0 < s := by linarith only [hs_lo]
  have hcan : p / s = (s / 3) * p := by
    field_simp [hs_pos.ne']
    nlinarith only [hs_sq]
  -- Wait: rewrite linear term in zV via lin + err, or check sign of zV - err!
  set lin : ℝ := -3 / 4 * da - (s / 3) * p * dx
  set err : ℝ := 2 * da ^ 2 + 4 * dx ^ 2
  have hda2 : 0 ≤ da ^ 2 := sq_nonneg da
  have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
  have hlin_lo : -(1 / 200 : ℝ) ≤ lin := by
    have hdab : -(1 / 600 : ℝ) ≤ da ∧ da ≤ 1 / 600 := abs_le.mp hda
    have hdxb : -(1 / 600 : ℝ) ≤ dx ∧ dx ≤ 1 / 600 := abs_le.mp hdx
    have hsp_hi : (s / 3) * p ≤ 19 / 10 := by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
    have hsp_lo : 0 ≤ (s / 3) * p := by nlinarith only [hs_lo, hp_lo]
    dsimp only [lin]
    nlinarith only [hdab.1, hdab.2, hdxb.1, hdxb.2, hsp_hi, hsp_lo]
  have hlin_min_err : -(5 / 92 : ℝ) ≤ lin - err := by
    have h1 : err ≤ 1 / 60000 := by
      have hdab := abs_le.mp hda
      have hdxb := abs_le.mp hdx
      dsimp only [err]
      nlinarith only [hdab.1, hdab.2, hdxb.1, hdxb.2]
    linarith only [hlin_lo, h1]
  have hmono : 20 * (lin - err) + 184 * (lin - err) ^ 2 ≤ 20 * zV + 184 * zV ^ 2 := by
    have hd : (lin - err) ≤ zV := by dsimp only [lin, err] at hzV_lb ⊢; linarith only [hzV_lb]
    have hsum : 0 ≤ 20 + 184 * (zV + (lin - err)) := by linarith only [hlin_min_err, hd]
    have hfact : (20 * zV + 184 * zV ^ 2) - (20 * (lin - err) + 184 * (lin - err) ^ 2) =
        (zV - (lin - err)) * (20 + 184 * (zV + (lin - err))) := by ring
    linarith only [hfact, mul_nonneg (sub_nonneg.mpr hd) hsum]
  have herr_nn : 0 ≤ err := by positivity
  have hlin_abs : lin ≤ 1 / 200 ∧ -(1 / 200 : ℝ) ≤ lin := by
    have hdab := abs_le.mp hda
    have hdxb := abs_le.mp hdx
    have hsp_hi : (s / 3) * p ≤ 19 / 10 := by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
    have hsp_lo : 0 ≤ (s / 3) * p := by nlinarith only [hs_lo, hp_lo]
    dsimp only [lin]
    constructor <;> nlinarith only [hdab.1, hdab.2, hdxb.1, hdxb.2, hsp_hi, hsp_lo]
  have hcross : 368 * lin * err ≤ 8 * (da ^ 2 + dx ^ 2) := by
    have hle : lin ≤ 1 / 200 := hlin_abs.1
    have herr_ub : err ≤ 4 * (da ^ 2 + dx ^ 2) := by dsimp only [err]; linarith only [hda2, hdx2]
    nlinarith only [hle, herr_nn, herr_ub, hda2, hdx2]
  have hsq_lb : 184 * lin ^ 2 - 8 * (da ^ 2 + dx ^ 2) ≤ 184 * (lin - err) ^ 2 := by
    have heq : 184 * (lin - err) ^ 2 = 184 * lin ^ 2 - 368 * lin * err + 184 * err ^ 2 := by ring
    have he2 : 0 ≤ 184 * err ^ 2 := by positivity
    linarith only [heq, hcross, he2]
  have hcan2 : 20 * p / s * dx = 20 * (s / 3) * p * dx := by
    rw [show 20 * p / s * dx = 20 * (p / s) * dx by ring, hcan]; ring
  have hk_lo : 18 / 10 ≤ (s / 3) * p := by nlinarith only [hs_lo, hp_lo]
  have hq : 0 ≤ (103.5 : ℝ) * da ^ 2 - 40 * da ^ 2 - 80 * dx ^ 2 - 8 * (da ^ 2 + dx ^ 2) + 184 * lin ^ 2 := by
    set k := (s / 3) * p
    have hfac : (103.5 : ℝ) * da ^ 2 - 40 * da ^ 2 - 80 * dx ^ 2 - 8 * (da ^ 2 + dx ^ 2) + 184 * lin ^ 2 =
        (12 * da + (23 / 2 : ℝ) * k * dx) ^ 2 + 15 * da ^ 2 + ((207 / 4 : ℝ) * k ^ 2 - 88) * dx ^ 2 := by
      simp only [lin, k]; ring
    have h1 : 0 ≤ (12 * da + (23 / 2 : ℝ) * k * dx) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 15 * da ^ 2 := by positivity
    have hk2 : (324 / 100 : ℝ) ≤ k ^ 2 := by nlinarith only [hk_lo]
    have h3 : 0 ≤ ((207 / 4 : ℝ) * k ^ 2 - 88) * dx ^ 2 := by
      have : 0 ≤ (207 / 4 : ℝ) * k ^ 2 - 88 := by linarith only [hk2]
      exact mul_nonneg this hdx2
    linarith only [hfac, h1, h2, h3]
  have hmain : (1 + 20 * zU + 184 * zU ^ 2) + (1 + 20 * (lin - err) + 184 * lin ^ 2 - 8 * (da ^ 2 + dx ^ 2)) + 20 * p / s * dx - 2 =
      (103.5 : ℝ) * da ^ 2 - 40 * da ^ 2 - 80 * dx ^ 2 - 8 * (da ^ 2 + dx ^ 2) + 184 * lin ^ 2 := by
    rw [hzU_eq, hcan2]; simp only [lin, err]; ring
  linarith only [hmono, hsq_lb, hmain, hq]

lemma loc_nonneg {a x : ℝ} (ha : (332 / 1000 : ℝ) ≤ a ∧ a ≤ 335 / 1000)
    (hx : (332 / 1000 : ℝ) ≤ x ∧ x ≤ 335 / 1000) : 0 ≤ objF a x := by
  set da := a - 1 / 3
  set dx := x - 1 / 3
  have hda : |da| ≤ 1 / 600 := abs_le.mpr ⟨by dsimp only [da]; linarith only [ha.1], by dsimp only [da]; linarith only [ha.2]⟩
  have hdx : |dx| ≤ 1 / 600 := abs_le.mpr ⟨by dsimp only [dx]; linarith only [hx.1], by dsimp only [dx]; linarith only [hx.2]⟩
  have hp_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d4]
  have hp_hi : Real.pi ≤ 31416 / 10000 := by linarith only [Real.pi_lt_d4]
  have hs_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 3 ≤ 1733 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  -- U(a) = 1 + zU
  set zU := 3 * da / 4
  have hzU_eq_U : 3 * (1 + a) / 4 = 1 + zU := by simp only [zU, da]; ring
  have hzU_bd : -(1 / 200 : ℝ) ≤ zU ∧ zU ≤ 1 / 200 := by
    have hb := abs_le.mp hda
    simp only [zU]; constructor <;> linarith only [hb.1, hb.2]
  have hU_pow := one_add_pow20_loc hzU_bd.1 hzU_bd.2
  rw [← hzU_eq_U] at hU_pow
  -- cos(pi * x) = (1/2) cos(pi * dx) - (sqrt(3)/2) sin(pi * dx)
  have hpi_x : Real.pi * x = Real.pi / 3 + Real.pi * dx := by simp only [dx]; ring
  have hcos_x : Real.cos (Real.pi * x) =
      (1 / 2 : ℝ) * Real.cos (Real.pi * dx) - (Real.sqrt 3 / 2) * Real.sin (Real.pi * dx) := by
    rw [hpi_x, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hpdx_abs : |Real.pi * dx| ≤ 1 / 190 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hdx_nn : 0 ≤ |dx| := abs_nonneg dx
    nlinarith only [hp_lo, hp_hi, hdx, hdx_nn]
  have hcos_lo := cos_ge_one_sub_sq_div_two (Real.pi * dx)
  have hcos_hi : Real.cos (Real.pi * dx) ≤ 1 := Real.cos_le_one _
  have hsin_hi := sin_le_add_sq_small hpdx_abs
  have hsin_lo : Real.pi * dx - (Real.pi * dx) ^ 2 / 1000 ≤ Real.sin (Real.pi * dx) := by
    have hm := sin_le_add_sq_small (by rwa [abs_neg] : |-(Real.pi * dx)| ≤ 1 / 190)
    rw [Real.sin_neg, neg_sq] at hm
    linarith only [hm]
  have h1pcos_lo : 3 / 2 - (Real.sqrt 3 / 2) * Real.pi * dx - 3 * dx ^ 2 ≤ 1 + Real.cos (Real.pi * x) := by
    have hsq : 0 ≤ dx ^ 2 := sq_nonneg dx
    have h_p2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hp_lo, hp_hi]
    have hrem : ((1 / 4 : ℝ) + Real.sqrt 3 / 2000) * Real.pi ^ 2 ≤ 3 := by
      nlinarith only [hs_lo, hs_hi, h_p2]
    have hmain : (1 / 2 : ℝ) * (Real.pi * dx) ^ 2 / 2 + (Real.sqrt 3 / 2) * ((Real.pi * dx) ^ 2 / 1000) =
        ((1 / 4 : ℝ) + Real.sqrt 3 / 2000) * Real.pi ^ 2 * dx ^ 2 := by ring
    nlinarith only [hcos_x, hcos_lo, hsin_hi, hrem, hmain, hsq, hs_lo]
  have h1pcos_hi : 1 + Real.cos (Real.pi * x) ≤ 3 / 2 - (Real.sqrt 3 / 2) * Real.pi * dx + 3 * dx ^ 2 := by
    have hsq : 0 ≤ dx ^ 2 := sq_nonneg dx
    have h_p2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hp_lo, hp_hi]
    have hrem : (Real.sqrt 3 / 2000) * Real.pi ^ 2 ≤ 3 := by
      nlinarith only [hs_lo, hs_hi, h_p2]
    nlinarith only [hcos_x, hcos_hi, hsin_lo, hrem, hsq, hs_lo]
  -- V(a, x) = 3 * (1 - a^2) / 4 * (1 + cos(pi*x)) = 1 + zV
  set cA := 3 * (1 - a ^ 2) / 4
  have hcA_eq : cA = 2 / 3 - da / 2 - 3 / 4 * da ^ 2 := by simp only [cA, da]; ring
  have hcA_bd : (0 : ℝ) ≤ cA ∧ cA ≤ 2 / 3 + 1 / 1200 := by
    have hda_b := abs_le.mp hda
    have hda2 : 0 ≤ da ^ 2 := sq_nonneg da
    rw [hcA_eq]; constructor <;> nlinarith only [hda_b.1, hda_b.2, hda2]
  set cB := 1 + Real.cos (Real.pi * x)
  have hcB_bd : (0 : ℝ) ≤ cB ∧ cB ≤ 2 := by
    have := Real.neg_one_le_cos (Real.pi * x)
    have := Real.cos_le_one (Real.pi * x)
    constructor <;> linarith
  set zV := cA * cB - 1
  have hzV_lb : -3 / 4 * da - (Real.sqrt 3 / 3) * Real.pi * dx - 2 * da ^ 2 - 4 * dx ^ 2 ≤ zV := by
    -- Lower bound cA * cB using cA >= 0 and cB >= B_lo
    set Blo := 3 / 2 - (Real.sqrt 3 / 2) * Real.pi * dx - 3 * dx ^ 2
    have hcAB1 : cA * Blo ≤ cA * cB := mul_le_mul_of_nonneg_left h1pcos_lo hcA_bd.1
    have hmul : cA * Blo - 1 = (-3 / 4 * da - (Real.sqrt 3 / 3) * Real.pi * dx) +
        (da / 2 * ((Real.sqrt 3 / 2) * Real.pi * dx) - 3 / 4 * da ^ 2 * (3 / 2 - (Real.sqrt 3 / 2) * Real.pi * dx) -
          (2 / 3 - da / 2 - 3 / 4 * da ^ 2) * 3 * dx ^ 2) := by
      rw [hcA_eq]; ring
    have hda_b := abs_le.mp hda
    have hdx_b := abs_le.mp hdx
    have hda2 : 0 ≤ da ^ 2 := sq_nonneg da
    have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
    have hsp_hi : Real.sqrt 3 / 2 * Real.pi ≤ 28 / 10 := by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
    have hsp_nn : 0 ≤ Real.sqrt 3 / 2 * Real.pi := by nlinarith only [hs_lo, hp_lo]
    have hlin_cB : |(Real.sqrt 3 / 2) * Real.pi * dx| ≤ 1 / 200 := by
      rw [abs_mul, abs_of_nonneg hsp_nn]
      have hdx_nn : 0 ≤ |dx| := abs_nonneg dx
      nlinarith only [hsp_hi, hsp_nn, hdx, hdx_nn]
    have h_dx_small := abs_le.mp hlin_cB
    have h1 : -((da ^ 2 + dx ^ 2) * (7 / 10)) ≤ da / 2 * ((Real.sqrt 3 / 2) * Real.pi * dx) := by
      have hab : |da * dx| ≤ (da ^ 2 + dx ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (da - dx), sq_nonneg (da + dx)]
      have hsp' : (Real.sqrt 3 / 4) * Real.pi ≤ 14 / 10 := by nlinarith only [hsp_hi]
      have ha1 := abs_le.mp hab
      have h_eq : da / 2 * ((Real.sqrt 3 / 2) * Real.pi * dx) = ((Real.sqrt 3 / 4) * Real.pi) * (da * dx) := by ring
      nlinarith only [h_eq, hsp', hsp_nn, ha1.1, ha1.2, hda2, hdx2]
    have h2 : -12 / 10 * da ^ 2 ≤ -(3 / 4 * da ^ 2 * (3 / 2 - (Real.sqrt 3 / 2) * Real.pi * dx)) := by
      nlinarith only [hda2, h_dx_small.1, h_dx_small.2]
    have h3 : -3 * dx ^ 2 ≤ -(cA * 3 * dx ^ 2) := by
      have : cA ≤ 1 := by linarith only [hcA_bd.2]
      nlinarith only [hcA_bd.1, this, hdx2]
    have h3' : -(cA * 3 * dx ^ 2) = -((2 / 3 - da / 2 - 3 / 4 * da ^ 2) * 3 * dx ^ 2) := by
      rw [hcA_eq]
    linarith only [hcAB1, hmul, h1, h2, h3, h3', hda2, hdx2]
  have hzV_bd : -(1 / 200 : ℝ) ≤ zV ∧ zV ≤ 1 / 200 := by
    have hda_b := abs_le.mp hda
    have hdx_b := abs_le.mp hdx
    have hda2 : 0 ≤ da ^ 2 := sq_nonneg da
    have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
    have h1 : -(1 / 200 : ℝ) ≤ zV := by
      have hsp_hi : (Real.sqrt 3 / 3) * Real.pi ≤ 19 / 10 := by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
      have hsp_lo : 0 ≤ (Real.sqrt 3 / 3) * Real.pi := by nlinarith only [hs_lo, hp_lo]
      nlinarith only [hzV_lb, hda_b.1, hda_b.2, hdx_b.1, hdx_b.2, hsp_hi, hsp_lo, hda2, hdx2]
    have h2 : zV ≤ 1 / 200 := by
      set Bhi := 3 / 2 - (Real.sqrt 3 / 2) * Real.pi * dx + 3 * dx ^ 2
      have hcAB2 : cA * cB ≤ cA * Bhi := mul_le_mul_of_nonneg_left h1pcos_hi hcA_bd.1
      have hBhi_bd : Bhi ≤ 3 / 2 + 1 / 200 := by
        have hsp_hi : Real.sqrt 3 / 2 * Real.pi ≤ 28 / 10 := by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
        have hsp_lo : 0 ≤ Real.sqrt 3 / 2 * Real.pi := by nlinarith only [hs_lo, hp_lo]
        dsimp only [Bhi]
        nlinarith only [hdx_b.1, hdx_b.2, hsp_hi, hsp_lo, hdx2]
      have hcA_hi2 : cA ≤ 2 / 3 + 1 / 1200 := hcA_bd.2
      have hcB_hi2 : 0 ≤ Bhi := by
        have := le_trans hcB_bd.1 h1pcos_hi
        exact this
      nlinarith only [hcAB2, hBhi_bd, hcA_hi2, hcB_hi2, hcA_bd.1]
    exact ⟨h1, h2⟩
  have hV_pow := one_add_pow20_loc hzV_bd.1 hzV_bd.2
  have hzV_eq_V : 3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * x)) / 4 = 1 + zV := by
    simp only [zV, cA, cB]; ring
  rw [← hzV_eq_V] at hV_pow
  have hq := loc_quad_arith hda hdx hp_lo hp_hi hs_lo hs_hi hs_sq (rfl : zU = 3 * da / 4) hzV_lb
  unfold objF
  change 0 ≤ (3 * (1 + a) / 4) ^ 20 + (3 * (1 - a ^ 2) * (1 + Real.cos (Real.pi * x)) / 4) ^ 20 + 20 * Real.pi / Real.sqrt 3 * dx - 2
  linarith only [hU_pow, hV_pow, hq]

end Sphere.Work.M436
