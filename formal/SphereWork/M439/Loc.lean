import SphereWork.M439.Core

open Sphere.Tasks

namespace Sphere.Work.M439

private lemma one_add_pow24_loc {z : ℝ} (hz : -(1 / 70 : ℝ) ≤ z) :
    1 + 24 * z + 240 * z ^ 2 ≤ (1 + z) ^ 24 := by
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz4 : 0 ≤ z ^ 4 := by positivity
  set q3 : ℝ := 1 + 3 * z + (298 / 100 : ℝ) * z ^ 2
  have h3_eq : (1 + z) ^ 3 - q3 = z ^ 2 * (1 / 50 + z) := by simp only [q3]; ring
  have h50 : 0 ≤ 1 / 50 + z := by linarith only [hz]
  have h3_bd : q3 ≤ (1 + z) ^ 3 := by
    have ha : 0 ≤ z ^ 2 * (1 / 50 + z) := mul_nonneg hz2 h50
    linarith only [h3_eq, ha]
  have hq3_nn : 0 ≤ q3 := by
    have : 0 ≤ 1 + 3 * z := by linarith only [hz]
    have : 0 ≤ (298 / 100 : ℝ) * z ^ 2 := by positivity
    simp only [q3]; linarith
  have h6_sq : q3 ^ 2 ≤ (1 + z) ^ 6 := by
    rw [show (1 + z) ^ 6 = ((1 + z) ^ 3) ^ 2 from by ring]
    nlinarith only [h3_bd, hq3_nn]
  set q6 : ℝ := 1 + 6 * z + (145 / 10 : ℝ) * z ^ 2
  have h6_eq : q3 ^ 2 - q6 = z ^ 2 * (23 / 50 + (447 / 25 : ℝ) * z) + (22201 / 2500 : ℝ) * z ^ 4 := by
    simp only [q3, q6]; ring
  have h6_bd : q6 ≤ (1 + z) ^ 6 := by
    have ha : 0 ≤ z ^ 2 * (23 / 50 + (447 / 25 : ℝ) * z) := mul_nonneg hz2 (by linarith only [hz])
    have hb : 0 ≤ (22201 / 2500 : ℝ) * z ^ 4 := by positivity
    linarith only [h6_sq, h6_eq, ha, hb]
  have hq6_nn : 0 ≤ q6 := by
    have : 0 ≤ 1 + 6 * z := by linarith only [hz]
    have : 0 ≤ (145 / 10 : ℝ) * z ^ 2 := by positivity
    simp only [q6]; linarith
  have h12_sq : q6 ^ 2 ≤ (1 + z) ^ 12 := by
    rw [show (1 + z) ^ 12 = ((1 + z) ^ 6) ^ 2 from by ring]
    nlinarith only [h6_bd, hq6_nn]
  set q12 : ℝ := 1 + 12 * z + 60 * z ^ 2
  have h12_eq : q6 ^ 2 - q12 = z ^ 2 * (5 + 174 * z) + (841 / 4 : ℝ) * z ^ 4 := by
    simp only [q6, q12]; ring
  have h12_bd : q12 ≤ (1 + z) ^ 12 := by
    have ha : 0 ≤ z ^ 2 * (5 + 174 * z) := mul_nonneg hz2 (by linarith only [hz])
    have hb : 0 ≤ (841 / 4 : ℝ) * z ^ 4 := by positivity
    linarith only [h12_sq, h12_eq, ha, hb]
  have hq12_nn : 0 ≤ q12 := by
    have : 0 ≤ 1 + 12 * z := by linarith only [hz]
    have : 0 ≤ 60 * z ^ 2 := by positivity
    simp only [q12]; linarith
  have h24_sq : q12 ^ 2 ≤ (1 + z) ^ 24 := by
    rw [show (1 + z) ^ 24 = ((1 + z) ^ 12) ^ 2 from by ring]
    nlinarith only [h12_bd, hq12_nn]
  have h24_eq : q12 ^ 2 - (1 + 24 * z + 240 * z ^ 2) = z ^ 2 * (24 + 1440 * z) + 3600 * z ^ 4 := by
    simp only [q12]; ring
  have ha : 0 ≤ z ^ 2 * (24 + 1440 * z) := mul_nonneg hz2 (by linarith only [hz])
  have hb : 0 ≤ 3600 * z ^ 4 := by positivity
  linarith only [h24_sq, h24_eq, ha, hb]

private lemma sin_le_add_sq_small {t : ℝ} (ht : |t| ≤ 1 / 60) :
    Real.sin t ≤ t + t ^ 2 / 100 := by
  by_cases h0 : 0 ≤ t
  · have hsin : Real.sin t ≤ t := Real.sin_le h0
    have hsq : 0 ≤ t ^ 2 / 100 := by positivity
    linarith only [hsin, hsq]
  · have h0' : 0 ≤ -t := by linarith only [h0]
    have ht_lo : -(1 / 60 : ℝ) ≤ t := (abs_le.mp ht).1
    have hut : -t ≤ 1 / 60 := by linarith only [ht_lo]
    have hs := (taylor_trig_bounds 0).2.2.2 (-t) h0'
    simp only [S_poly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    norm_num [Nat.factorial] at hs
    have hrem : (-t) ^ 3 / 6 ≤ t ^ 2 / 100 := by
      have : (-t) ^ 2 = t ^ 2 := by ring
      nlinarith only [h0', hut, this]
    linarith only [hs, hrem]

private lemma loc_quad_arith {dq dr dx zUq zUr zV p : ℝ}
    (hdq : |dq| ≤ 1 / 200) (hdr : |dr| ≤ 1 / 200) (hdx : |dx| ≤ 1 / 200)
    (hp_lo : 31415 / 10000 ≤ p) (hp_hi : p ≤ 31416 / 10000)
    (hzUq : zUq = -(3 / 2 : ℝ) * dq)
    (hzUr : zUr = -(3 / 2 : ℝ) * dr)
    (hzV_lb : (3 / 8 : ℝ) * (dq + dr) - (p / 2) * dx - (2 * (dq ^ 2 + dr ^ 2) + 2 * dx ^ 2) ≤ zV) :
    0 ≤ ((1 + 24 * zUq + 240 * zUq ^ 2) + (1 + 24 * zUr + 240 * zUr ^ 2)) / 2 +
          2 * (1 + 24 * zV + 240 * zV ^ 2) + 24 * p * dx - 3 := by
  set lin : ℝ := (3 / 8 : ℝ) * (dq + dr) - (p / 2) * dx
  set err : ℝ := 2 * (dq ^ 2 + dr ^ 2) + 2 * dx ^ 2
  have hdq2 : 0 ≤ dq ^ 2 := sq_nonneg dq
  have hdr2 : 0 ≤ dr ^ 2 := sq_nonneg dr
  have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
  have hdqb := abs_le.mp hdq
  have hdrb := abs_le.mp hdr
  have hdxb := abs_le.mp hdx
  have hlin_abs : -(1 / 80 : ℝ) ≤ lin ∧ lin ≤ 1 / 80 := by
    dsimp only [lin]; constructor <;> nlinarith only [hdqb.1, hdqb.2, hdrb.1, hdrb.2, hdxb.1, hdxb.2, hp_lo, hp_hi]
  have herr_bd : 0 ≤ err ∧ err ≤ 1 / 6000 := by
    dsimp only [err]; constructor <;> nlinarith only [hdqb.1, hdqb.2, hdrb.1, hdrb.2, hdxb.1, hdxb.2, hdq2, hdr2, hdx2]
  have hmono : 24 * (lin - err) + 240 * (lin - err) ^ 2 ≤ 24 * zV + 240 * zV ^ 2 := by
    have hd : lin - err ≤ zV := by dsimp only [lin, err] at hzV_lb ⊢; linarith only [hzV_lb]
    have hlo : -(1 / 70 : ℝ) ≤ lin - err := by linarith only [hlin_abs.1, herr_bd.2]
    have hsum : 0 ≤ 24 + 240 * (zV + (lin - err)) := by linarith only [hlo, hd]
    have hfact : (24 * zV + 240 * zV ^ 2) - (24 * (lin - err) + 240 * (lin - err) ^ 2) =
        (zV - (lin - err)) * (24 + 240 * (zV + (lin - err))) := by ring
    linarith only [hfact, mul_nonneg (sub_nonneg.mpr hd) hsum]
  have hcross : 480 * lin * err ≤ 12 * (dq ^ 2 + dr ^ 2 + dx ^ 2) := by
    nlinarith only [hlin_abs.2, herr_bd.1, herr_bd.2, hdq2, hdr2, hdx2]
  have hsq_lb : 240 * lin ^ 2 - 12 * (dq ^ 2 + dr ^ 2 + dx ^ 2) ≤ 240 * (lin - err) ^ 2 := by
    have heq : 240 * (lin - err) ^ 2 = 240 * lin ^ 2 - 480 * lin * err + 240 * err ^ 2 := by ring
    have he2 : 0 ≤ 240 * err ^ 2 := by positivity
    linarith only [heq, hcross, he2]
  set k : ℝ := p / 2
  have hk_lo : (157 / 100 : ℝ) ≤ k := by dsimp only [k]; linarith only [hp_lo]
  have hq : 0 ≤ 270 * (dq ^ 2 + dr ^ 2) + 480 * lin ^ 2 - 48 * err - 24 * (dq ^ 2 + dr ^ 2 + dx ^ 2) := by
    have hsub : 270 * (dq ^ 2 + dr ^ 2) + 480 * lin ^ 2 - 48 * err - 24 * (dq ^ 2 + dr ^ 2 + dx ^ 2) =
        (11 * (dq + dr) - (180 / 11 : ℝ) * k * dx) ^ 2 + (43 / 2 : ℝ) * (dq + dr) ^ 2 +
          75 * (dq - dr) ^ 2 + ((25680 / 121 : ℝ) * k ^ 2 - 120) * dx ^ 2 := by
      simp only [lin, err, k]; ring
    have h1 : 0 ≤ (11 * (dq + dr) - (180 / 11 : ℝ) * k * dx) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (43 / 2 : ℝ) * (dq + dr) ^ 2 := by positivity
    have h3 : 0 ≤ 75 * (dq - dr) ^ 2 := by positivity
    have hk2 : (246 / 100 : ℝ) ≤ k ^ 2 := by nlinarith only [hk_lo]
    have h4 : 0 ≤ ((25680 / 121 : ℝ) * k ^ 2 - 120) * dx ^ 2 := mul_nonneg (by linarith only [hk2]) hdx2
    linarith only [hsub, h1, h2, h3, h4]
  have hmain : ((1 + 24 * zUq + 240 * zUq ^ 2) + (1 + 24 * zUr + 240 * zUr ^ 2)) / 2 +
        2 * (1 + 24 * (lin - err) + (240 * lin ^ 2 - 12 * (dq ^ 2 + dr ^ 2 + dx ^ 2))) + 24 * p * dx - 3 =
      270 * (dq ^ 2 + dr ^ 2) + 480 * lin ^ 2 - 48 * err - 24 * (dq ^ 2 + dr ^ 2 + dx ^ 2) := by
    rw [hzUq, hzUr]; simp only [lin, err]; ring
  linarith only [hmono, hsq_lb, hmain, hq]

lemma loc_nonneg {q r x : ℝ}
    (hq : (33622 / 102400 : ℝ) ≤ q ∧ q ≤ 34644 / 102400)
    (hr : (33622 / 102400 : ℝ) ≤ r ∧ r ≤ 34644 / 102400)
    (hx : (50688 / 102400 : ℝ) ≤ x ∧ x ≤ 51712 / 102400) :
    0 ≤ objF q r x := by
  set dq := q - 1 / 3
  set dr := r - 1 / 3
  set dx := x - 1 / 2
  have hdq : |dq| ≤ 1 / 200 := abs_le.mpr ⟨by dsimp only [dq]; linarith only [hq.1], by dsimp only [dq]; linarith only [hq.2]⟩
  have hdr : |dr| ≤ 1 / 200 := abs_le.mpr ⟨by dsimp only [dr]; linarith only [hr.1], by dsimp only [dr]; linarith only [hr.2]⟩
  have hdx : |dx| ≤ 1 / 200 := abs_le.mpr ⟨by dsimp only [dx]; linarith only [hx.1], by dsimp only [dx]; linarith only [hx.2]⟩
  have hdqb := abs_le.mp hdq
  have hdrb := abs_le.mp hdr
  have hdxb := abs_le.mp hdx
  have hdq2 : 0 ≤ dq ^ 2 := sq_nonneg dq
  have hdr2 : 0 ≤ dr ^ 2 := sq_nonneg dr
  have hdx2 : 0 ≤ dx ^ 2 := sq_nonneg dx
  have hp_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d4]
  have hp_hi : Real.pi ≤ 31416 / 10000 := by linarith only [Real.pi_lt_d4]
  set zUq := -(3 / 2 : ℝ) * dq
  set zUr := -(3 / 2 : ℝ) * dr
  have hUq_eq : 3 * (1 - q) / 2 = 1 + zUq := by simp only [zUq, dq]; ring
  have hUr_eq : 3 * (1 - r) / 2 = 1 + zUr := by simp only [zUr, dr]; ring
  have hUq_pow := one_add_pow24_loc (by dsimp only [zUq]; linarith only [hdqb.2] : -(1 / 70 : ℝ) ≤ zUq)
  have hUr_pow := one_add_pow24_loc (by dsimp only [zUr]; linarith only [hdrb.2] : -(1 / 70 : ℝ) ≤ zUr)
  rw [← hUq_eq] at hUq_pow
  rw [← hUr_eq] at hUr_pow
  -- sqrt(q*r) bounds
  have hqr_nn : 0 ≤ q * r := by nlinarith only [hq.1, hr.1]
  have hsqr_lo : 1 / 3 + (dq + dr) / 2 - (dq - dr) ^ 2 / 2 ≤ Real.sqrt (q * r) := by
    set L : ℝ := 1 / 3 + (dq + dr) / 2 - (dq - dr) ^ 2 / 2
    have hL0 : 0 ≤ L := by dsimp only [L]; nlinarith only [hdqb.1, hdrb.1, hdqb.2, hdrb.2, hdq2, hdr2]
    have hL2 : L ^ 2 ≤ q * r := by
      have heq : q * r - L ^ 2 = (dq - dr) ^ 2 * (1 / 12 + (dq + dr) / 2 - (dq - dr) ^ 2 / 4) := by
        dsimp only [L, dq, dr]; ring
      have hfac : 0 ≤ 1 / 12 + (dq + dr) / 2 - (dq - dr) ^ 2 / 4 := by
        nlinarith only [hdqb.1, hdqb.2, hdrb.1, hdrb.2, hdq2, hdr2]
      linarith only [heq, mul_nonneg (sq_nonneg (dq - dr)) hfac]
    exact Real.le_sqrt_of_sq_le hL2
  have hsqr_hi : Real.sqrt (q * r) ≤ 1 / 3 + (dq + dr) / 2 := by
    have hA0 : 0 ≤ 1 / 3 + (dq + dr) / 2 := by linarith only [hdqb.1, hdrb.1]
    have hA2 : q * r ≤ (1 / 3 + (dq + dr) / 2) ^ 2 := by
      have : (1 / 3 + (dq + dr) / 2) ^ 2 - q * r = (dq - dr) ^ 2 / 4 := by dsimp only [dq, dr]; ring
      linarith only [this, sq_nonneg (dq - dr)]
    exact Real.sqrt_le_iff.mpr ⟨hA0, hA2⟩
  -- sqrt((1-q)*(1-r)) bounds
  have homq_nn : 0 ≤ (1 - q) * (1 - r) := by nlinarith only [hq.2, hr.2]
  have hsom_lo : 2 / 3 - (dq + dr) / 2 - (dq - dr) ^ 2 / 4 ≤ Real.sqrt ((1 - q) * (1 - r)) := by
    set B : ℝ := 2 / 3 - (dq + dr) / 2 - (dq - dr) ^ 2 / 4
    have hB2 : B ^ 2 ≤ (1 - q) * (1 - r) := by
      have heq : (1 - q) * (1 - r) - B ^ 2 = (dq - dr) ^ 2 * (1 / 12 - (dq + dr) / 4 - (dq - dr) ^ 2 / 16) := by
        dsimp only [B, dq, dr]; ring
      have hfac : 0 ≤ 1 / 12 - (dq + dr) / 4 - (dq - dr) ^ 2 / 16 := by
        nlinarith only [hdqb.1, hdqb.2, hdrb.1, hdrb.2, hdq2, hdr2]
      linarith only [heq, mul_nonneg (sq_nonneg (dq - dr)) hfac]
    exact Real.le_sqrt_of_sq_le hB2
  have hsom_hi : Real.sqrt ((1 - q) * (1 - r)) ≤ 2 / 3 - (dq + dr) / 2 := by
    have hB0 : 0 ≤ 2 / 3 - (dq + dr) / 2 := by linarith only [hdqb.2, hdrb.2]
    have hB2 : (1 - q) * (1 - r) ≤ (2 / 3 - (dq + dr) / 2) ^ 2 := by
      have : (2 / 3 - (dq + dr) / 2) ^ 2 - (1 - q) * (1 - r) = (dq - dr) ^ 2 / 4 := by dsimp only [dq, dr]; ring
      linarith only [this, sq_nonneg (dq - dr)]
    exact Real.sqrt_le_iff.mpr ⟨hB0, hB2⟩
  -- cos(pi*x) = -sin(pi*dx)
  have hcos_eq : Real.cos (Real.pi * x) = -Real.sin (Real.pi * dx) := by
    rw [show Real.pi * x = Real.pi / 2 + Real.pi * dx by dsimp only [dx]; ring]
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hpdx_abs : |Real.pi * dx| ≤ 1 / 60 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hdx_nn : 0 ≤ |dx| := abs_nonneg dx
    nlinarith only [hp_lo, hp_hi, hdx, hdx_nn]
  have hsin_hi := sin_le_add_sq_small hpdx_abs
  have hsin_lo : Real.pi * dx - (Real.pi * dx) ^ 2 / 100 ≤ Real.sin (Real.pi * dx) := by
    have hm := sin_le_add_sq_small (by rwa [abs_neg] : |-(Real.pi * dx)| ≤ 1 / 60)
    rw [Real.sin_neg, neg_sq] at hm
    linarith only [hm]
  have hcos_lo : -Real.pi * dx - dx ^ 2 / 10 ≤ Real.cos (Real.pi * x) := by
    have hp2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hp_lo, hp_hi]
    nlinarith only [hcos_eq, hsin_hi, hp2, hdx2]
  have hcos_hi : Real.cos (Real.pi * x) ≤ -Real.pi * dx + dx ^ 2 / 10 := by
    have hp2 : Real.pi ^ 2 ≤ 10 := by nlinarith only [hp_lo, hp_hi]
    nlinarith only [hcos_eq, hsin_lo, hp2, hdx2]
  -- Bound gapBase + sqrt(qr)
  set S1 := Real.sqrt ((1 - q) * (1 - r))
  set C1 := Real.cos (Real.pi * x)
  have hS1_nn : 0 ≤ S1 := Real.sqrt_nonneg _
  have hdq_dr : (dq - dr) ^ 2 ≤ 2 * (dq ^ 2 + dr ^ 2) := by nlinarith only [sq_nonneg (dq + dr)]
  have hdx2_ub : dx ^ 2 ≤ 1 / 40000 := by nlinarith only [hdxb.1, hdxb.2]
  have hdq2_ub : dq ^ 2 ≤ 1 / 40000 := by nlinarith only [hdqb.1, hdqb.2]
  have hdr2_ub : dr ^ 2 ≤ 1 / 40000 := by nlinarith only [hdrb.1, hdrb.2]
  have hS1_hi : S1 ≤ 7 / 10 := by linarith only [hsom_hi, hdqb.1, hdrb.1]
  have hpi_dx_abs : -(1 / 60 : ℝ) ≤ Real.pi * dx ∧ Real.pi * dx ≤ 1 / 60 := abs_le.mp hpdx_abs
  have hC1_abs : -2 / 100 ≤ C1 ∧ C1 ≤ 2 / 100 := by
    constructor <;> linarith only [hcos_lo, hcos_hi, hpi_dx_abs.1, hpi_dx_abs.2, hdx2_ub, hdx2]
  have hdiff_S1 : -(1 / 100 : ℝ) ≤ S1 - 2 / 3 ∧ S1 - 2 / 3 ≤ 1 / 100 := by
    constructor <;> linarith only [hsom_lo, hsom_hi, hdqb.1, hdqb.2, hdrb.1, hdrb.2, hdq_dr, hdq2_ub, hdr2_ub, hdq2, hdr2]
  -- Lower bound S1 * C1 + (2/3) * pi * dx:
  have hcross1 : -(1 / 10 : ℝ) * dx ^ 2 ≤ S1 * (C1 + Real.pi * dx) := by
    have hc : -(dx ^ 2 / 10) ≤ C1 + Real.pi * dx := by linarith only [hcos_lo]
    nlinarith only [hS1_nn, hS1_hi, hc, hdx2]
  have hcross2 : -(1 / 100 : ℝ) * (dq ^ 2 + dr ^ 2) - (4 / 5 : ℝ) * (dq ^ 2 + dr ^ 2) - (8 / 5 : ℝ) * dx ^ 2 ≤
      (2 / 3 - S1) * (Real.pi * dx) := by
    have hd1 : (dq + dr) / 2 ≤ 2 / 3 - S1 := by linarith only [hsom_hi]
    have hd2 : 2 / 3 - S1 ≤ (dq + dr) / 2 + (dq - dr) ^ 2 / 4 := by linarith only [hsom_lo]
    have hab1 : |dq * dx| ≤ (dq ^ 2 + dx ^ 2) / 2 := abs_le.mpr ⟨by nlinarith only [sq_nonneg (dq + dx)], by nlinarith only [sq_nonneg (dq - dx)]⟩
    have hab2 : |dr * dx| ≤ (dr ^ 2 + dx ^ 2) / 2 := abs_le.mpr ⟨by nlinarith only [sq_nonneg (dr + dx)], by nlinarith only [sq_nonneg (dr - dx)]⟩
    have hpdx_bd : -(1 / 50 : ℝ) ≤ Real.pi * dx ∧ Real.pi * dx ≤ 1 / 50 :=
      ⟨by linarith only [hpi_dx_abs.1], by linarith only [hpi_dx_abs.2]⟩
    have hpi_d : |(Real.pi / 2) * (dq * dx + dr * dx)| ≤ (4 / 5 : ℝ) * (dq ^ 2 + dr ^ 2) + (8 / 5 : ℝ) * dx ^ 2 := by
      have ha1 := abs_le.mp hab1
      have ha2 := abs_le.mp hab2
      rw [abs_le]; constructor <;> nlinarith only [hp_lo, hp_hi, ha1.1, ha1.2, ha2.1, ha2.2, hdq2, hdr2, hdx2]
    have hlin_id : (2 / 3 - S1) * (Real.pi * dx) =
        ((dq + dr) / 2) * (Real.pi * dx) + (2 / 3 - S1 - (dq + dr) / 2) * (Real.pi * dx) := by ring
    have hlin1 : (dq + dr) / 2 * (Real.pi * dx) = (Real.pi / 2) * (dq * dx + dr * dx) := by ring
    have hrem1 : -(1 / 50 : ℝ) * ((dq - dr) ^ 2 / 4) ≤ (2 / 3 - S1 - (dq + dr) / 2) * (Real.pi * dx) := by
      have hn0 : 0 ≤ 2 / 3 - S1 - (dq + dr) / 2 := by linarith only [hd1]
      have hn1 : 2 / 3 - S1 - (dq + dr) / 2 ≤ (dq - dr) ^ 2 / 4 := by linarith only [hd2]
      nlinarith only [hn0, hn1, hpdx_bd.1]
    have hpi_d1 := (abs_le.mp hpi_d).1
    nlinarith only [hlin_id, hlin1, hpi_d1, hrem1, hdq_dr, hdq2, hdr2, hdx2]
  have hcomb_sc : -(1 : ℝ) * (dq ^ 2 + dr ^ 2) - (17 / 10 : ℝ) * dx ^ 2 - 2 / 3 * Real.pi * dx ≤ S1 * C1 := by
    have hid : S1 * C1 = -2 / 3 * Real.pi * dx + S1 * (C1 + Real.pi * dx) + (2 / 3 - S1) * (Real.pi * dx) := by ring
    linarith only [hid, hcross1, hcross2, hdq2, hdr2, hdx2]
  set zV := 3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4 - 1
  have hzV_eq : 3 * (1 + gapBase q r x + Real.sqrt (q * r)) / 4 = 1 + zV := by simp only [zV]; ring
  have hzV_lb : (3 / 8 : ℝ) * (dq + dr) - (Real.pi / 2) * dx - (2 * (dq ^ 2 + dr ^ 2) + 2 * dx ^ 2) ≤ zV := by
    have hgb : gapBase q r x = S1 * C1 := rfl
    dsimp only [zV]
    linarith only [hgb, hcomb_sc, hsqr_lo, hdq_dr, hdq2, hdr2, hdx2]
  have hzV_lo : -(1 / 70 : ℝ) ≤ zV := by
    linarith only [hzV_lb, hdqb.1, hdrb.1, hpi_dx_abs.2, hdq2_ub, hdr2_ub, hdx2_ub]
  have hV_pow := one_add_pow24_loc hzV_lo
  rw [← hzV_eq] at hV_pow
  have hq := loc_quad_arith hdq hdr hdx hp_lo hp_hi rfl rfl hzV_lb
  unfold objF
  dsimp only [zUq, zUr] at hUq_pow hUr_pow
  dsimp only [dx] at hq
  linarith only [hUq_pow, hUr_pow, hV_pow, hq]

end Sphere.Work.M439
