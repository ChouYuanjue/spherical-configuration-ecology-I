import SphereWork.M439.Core

open Sphere.Tasks

namespace Sphere.Work.M439

private lemma cosLbN_arith (c1 c2 c3 c4 c5 c6 c7 : NIV) {x thi : ℝ}
    (hcos_nn : 0 ≤ Real.cos (Real.pi * x)) (hthi0 : 0 ≤ thi)
    (hcos_mono : Real.cos thi ≤ Real.cos (Real.pi * x))
    (hc1 : (S_nat : ℝ) * (thi ^ 2 / 2) ≤ c1.2)
    (hc2 : (c2.1 : ℝ) ≤ S_nat * (thi ^ 4 / 24))
    (hc3 : (S_nat : ℝ) * (thi ^ 6 / 720) ≤ c3.2)
    (hc4 : (c4.1 : ℝ) ≤ S_nat * (thi ^ 8 / 40320))
    (hc5 : (S_nat : ℝ) * (thi ^ 10 / 3628800) ≤ c5.2)
    (hc6 : (c6.1 : ℝ) ≤ S_nat * (thi ^ 12 / 479001600))
    (hc7 : (S_nat : ℝ) * (thi ^ 14 / 87178291200) ≤ c7.2) :
    (((S_nat + c2.1 + c4.1 + c6.1) - (c1.2 + c3.2 + c5.2 + c7.2) : ℕ) : ℝ) ≤ S_nat * Real.cos (Real.pi * x) := by
  by_cases hsub : c1.2 + c3.2 + c5.2 + c7.2 ≤ S_nat + c2.1 + c4.1 + c6.1
  · rw [Nat.cast_sub hsub]; push_cast
    have hle : C_poly 8 thi ≤ Real.cos (Real.pi * x) := le_trans (cos_ge_C8 hthi0) hcos_mono
    have hbd : (S_nat : ℝ) + c2.1 + c4.1 + c6.1 - (c1.2 + c3.2 + c5.2 + c7.2) ≤ S_nat * C_poly 8 thi := by
      rw [C8_eq]
      have hsum : (S_nat : ℝ) * ((1 + thi ^ 4 / 24 + thi ^ 8 / 40320 + thi ^ 12 / 479001600) -
            (thi ^ 2 / 2 + thi ^ 6 / 720 + thi ^ 10 / 3628800 + thi ^ 14 / 87178291200)) =
          (S_nat : ℝ) + S_nat * (thi ^ 4 / 24) + S_nat * (thi ^ 8 / 40320) + S_nat * (thi ^ 12 / 479001600) -
            (S_nat * (thi ^ 2 / 2) + S_nat * (thi ^ 6 / 720) + S_nat * (thi ^ 10 / 3628800) + S_nat * (thi ^ 14 / 87178291200)) := by ring
      rw [hsum]; linarith only [hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    linarith only [hbd, mul_le_mul_of_nonneg_left hle S_posR.le]
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge hsub), Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hcos_nn

private lemma cosUbN_arith (c1 c2 c3 c4 c5 c6 c7 c8 : NIV) {x tlo : ℝ}
    (hcos_nn : 0 ≤ Real.cos (Real.pi * x)) (hcos_le1 : Real.cos (Real.pi * x) ≤ 1)
    (htlo0 : 0 ≤ tlo) (hcos_mono : Real.cos (Real.pi * x) ≤ Real.cos tlo)
    (hc1 : (c1.1 : ℝ) ≤ S_nat * (tlo ^ 2 / 2))
    (hc2 : (S_nat : ℝ) * (tlo ^ 4 / 24) ≤ c2.2)
    (hc3 : (c3.1 : ℝ) ≤ S_nat * (tlo ^ 6 / 720))
    (hc4 : (S_nat : ℝ) * (tlo ^ 8 / 40320) ≤ c4.2)
    (hc5 : (c5.1 : ℝ) ≤ S_nat * (tlo ^ 10 / 3628800))
    (hc6 : (S_nat : ℝ) * (tlo ^ 12 / 479001600) ≤ c6.2)
    (hc7 : (c7.1 : ℝ) ≤ S_nat * (tlo ^ 14 / 87178291200))
    (hc8 : (S_nat : ℝ) * (tlo ^ 16 / 20922789888000) ≤ c8.2) :
    (S_nat : ℝ) * Real.cos (Real.pi * x) ≤ ((min S_nat ((S_nat + c2.2 + c4.2 + c6.2 + c8.2) - (c1.1 + c3.1 + c5.1 + c7.1)) : ℕ) : ℝ) := by
  have hnn : (S_nat : ℝ) * Real.cos (Real.pi * x) ≤
      ((S_nat + c2.2 + c4.2 + c6.2 + c8.2 : ℕ) : ℝ) - ((c1.1 + c3.1 + c5.1 + c7.1 : ℕ) : ℝ) := by
    have hle : Real.cos (Real.pi * x) ≤ C_poly 9 tlo := le_trans hcos_mono (cos_le_C9 htlo0)
    push_cast
    have hbd : S_nat * C_poly 9 tlo ≤ (S_nat : ℝ) + c2.2 + c4.2 + c6.2 + c8.2 - (c1.1 + c3.1 + c5.1 + c7.1) := by
      rw [C9_eq]
      have hsum : (S_nat : ℝ) * ((1 + tlo ^ 4 / 24 + tlo ^ 8 / 40320 + tlo ^ 12 / 479001600 + tlo ^ 16 / 20922789888000) -
            (tlo ^ 2 / 2 + tlo ^ 6 / 720 + tlo ^ 10 / 3628800 + tlo ^ 14 / 87178291200)) =
          (S_nat : ℝ) + S_nat * (tlo ^ 4 / 24) + S_nat * (tlo ^ 8 / 40320) + S_nat * (tlo ^ 12 / 479001600) + S_nat * (tlo ^ 16 / 20922789888000) -
            (S_nat * (tlo ^ 2 / 2) + S_nat * (tlo ^ 6 / 720) + S_nat * (tlo ^ 10 / 3628800) + S_nat * (tlo ^ 14 / 87178291200)) := by ring
      rw [hsum]; linarith only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]
    linarith only [hbd, mul_le_mul_of_nonneg_left hle S_posR.le]
  have hsub : c1.1 + c3.1 + c5.1 + c7.1 ≤ S_nat + c2.2 + c4.2 + c6.2 + c8.2 := by
    have h0 : (0 : ℝ) ≤ ((S_nat + c2.2 + c4.2 + c6.2 + c8.2 : ℕ) : ℝ) - ((c1.1 + c3.1 + c5.1 + c7.1 : ℕ) : ℝ) :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) hcos_nn) hnn
    exact_mod_cast (by linarith only [h0] : ((c1.1 + c3.1 + c5.1 + c7.1 : ℕ) : ℝ) ≤ ((S_nat + c2.2 + c4.2 + c6.2 + c8.2 : ℕ) : ℝ))
  rw [Nat.cast_min, le_min_iff]
  refine ⟨mul_le_mul_of_nonneg_left hcos_le1 S_posR.le |>.trans_eq (mul_one _), ?_⟩
  rw [Nat.cast_sub hsub]; exact hnn

private lemma sinLbN_arith (t s1 s2 s3 s4 s5 : NIV) {x tlo : ℝ}
    (hsin_nn : 0 ≤ Real.sin (Real.pi * x)) (htlo0 : 0 ≤ tlo)
    (hsin_mono : Real.sin tlo ≤ Real.sin (Real.pi * x))
    (ht : (t.1 : ℝ) ≤ S_nat * tlo)
    (hs1 : (S_nat : ℝ) * (tlo ^ 3 / 6) ≤ s1.2)
    (hs2 : (s2.1 : ℝ) ≤ S_nat * (tlo ^ 5 / 120))
    (hs3 : (S_nat : ℝ) * (tlo ^ 7 / 5040) ≤ s3.2)
    (hs4 : (s4.1 : ℝ) ≤ S_nat * (tlo ^ 9 / 362880))
    (hs5 : (S_nat : ℝ) * (tlo ^ 11 / 39916800) ≤ s5.2) :
    (((t.1 + s2.1 + s4.1) - (s1.2 + s3.2 + s5.2) : ℕ) : ℝ) ≤ S_nat * Real.sin (Real.pi * x) := by
  by_cases hsub : s1.2 + s3.2 + s5.2 ≤ t.1 + s2.1 + s4.1
  · rw [Nat.cast_sub hsub]; push_cast
    have hle : S_poly 6 tlo ≤ Real.sin (Real.pi * x) := le_trans (sin_ge_S6 htlo0) hsin_mono
    have hbd : (t.1 : ℝ) + s2.1 + s4.1 - (s1.2 + s3.2 + s5.2) ≤ S_nat * S_poly 6 tlo := by
      rw [S6_eq]
      have hsum : (S_nat : ℝ) * ((tlo + tlo ^ 5 / 120 + tlo ^ 9 / 362880) - (tlo ^ 3 / 6 + tlo ^ 7 / 5040 + tlo ^ 11 / 39916800)) =
          (S_nat : ℝ) * tlo + S_nat * (tlo ^ 5 / 120) + S_nat * (tlo ^ 9 / 362880) -
            (S_nat * (tlo ^ 3 / 6) + S_nat * (tlo ^ 7 / 5040) + S_nat * (tlo ^ 11 / 39916800)) := by ring
      rw [hsum]; linarith only [ht, hs1, hs2, hs3, hs4, hs5]
    linarith only [hbd, mul_le_mul_of_nonneg_left hle S_posR.le]
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge hsub), Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hsin_nn

private lemma sinUbN_arith (t s1 s2 s3 s4 s5 s6 : NIV) {x thi : ℝ}
    (hsin_nn : 0 ≤ Real.sin (Real.pi * x)) (hsin_le1 : Real.sin (Real.pi * x) ≤ 1)
    (hthi0 : 0 ≤ thi) (hsin_mono : Real.sin (Real.pi * x) ≤ Real.sin thi)
    (ht : (S_nat : ℝ) * thi ≤ t.2)
    (hs1 : (s1.1 : ℝ) ≤ S_nat * (thi ^ 3 / 6))
    (hs2 : (S_nat : ℝ) * (thi ^ 5 / 120) ≤ s2.2)
    (hs3 : (s3.1 : ℝ) ≤ S_nat * (thi ^ 7 / 5040))
    (hs4 : (S_nat : ℝ) * (thi ^ 9 / 362880) ≤ s4.2)
    (hs5 : (s5.1 : ℝ) ≤ S_nat * (thi ^ 11 / 39916800))
    (hs6 : (S_nat : ℝ) * (thi ^ 13 / 6227020800) ≤ s6.2) :
    (S_nat : ℝ) * Real.sin (Real.pi * x) ≤ ((min S_nat ((t.2 + s2.2 + s4.2 + s6.2) - (s1.1 + s3.1 + s5.1)) : ℕ) : ℝ) := by
  have hnn : (S_nat : ℝ) * Real.sin (Real.pi * x) ≤
      ((t.2 + s2.2 + s4.2 + s6.2 : ℕ) : ℝ) - ((s1.1 + s3.1 + s5.1 : ℕ) : ℝ) := by
    have hle : Real.sin (Real.pi * x) ≤ S_poly 7 thi := le_trans hsin_mono (sin_le_S7 hthi0)
    push_cast
    have hbd : S_nat * S_poly 7 thi ≤ (t.2 : ℝ) + s2.2 + s4.2 + s6.2 - (s1.1 + s3.1 + s5.1) := by
      rw [S7_eq]
      have hsum : (S_nat : ℝ) * ((thi + thi ^ 5 / 120 + thi ^ 9 / 362880 + thi ^ 13 / 6227020800) -
            (thi ^ 3 / 6 + thi ^ 7 / 5040 + thi ^ 11 / 39916800)) =
          (S_nat : ℝ) * thi + S_nat * (thi ^ 5 / 120) + S_nat * (thi ^ 9 / 362880) + S_nat * (thi ^ 13 / 6227020800) -
            (S_nat * (thi ^ 3 / 6) + S_nat * (thi ^ 7 / 5040) + S_nat * (thi ^ 11 / 39916800)) := by ring
      rw [hsum]; linarith only [ht, hs1, hs2, hs3, hs4, hs5, hs6]
    linarith only [hbd, mul_le_mul_of_nonneg_left hle S_posR.le]
  have hsub : s1.1 + s3.1 + s5.1 ≤ t.2 + s2.2 + s4.2 + s6.2 := by
    have h0 : (0 : ℝ) ≤ ((t.2 + s2.2 + s4.2 + s6.2 : ℕ) : ℝ) - ((s1.1 + s3.1 + s5.1 : ℕ) : ℝ) :=
      le_trans (mul_nonneg (Nat.cast_nonneg _) hsin_nn) hnn
    exact_mod_cast (by linarith only [h0] : ((s1.1 + s3.1 + s5.1 : ℕ) : ℝ) ≤ ((t.2 + s2.2 + s4.2 + s6.2 : ℕ) : ℝ))
  rw [Nat.cast_min, le_min_iff]
  refine ⟨mul_le_mul_of_nonneg_left hsin_le1 S_posR.le |>.trans_eq (mul_one _), ?_⟩
  rw [Nat.cast_sub hsub]; exact hnn

private lemma trig_setup {x_iv : NIV} {x : ℝ} (hx : InNIV x_iv x)
    (hx_hi : x ≤ 1 / 2) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000)) :
    let tlo := ((x_iv.1 : ℝ) / S_nat) * ((PI_L : ℝ) / S_nat)
    let thi := ((x_iv.2 : ℝ) / S_nat) * ((PI_H : ℝ) / S_nat)
    0 ≤ Real.pi * x ∧ Real.pi * x ≤ Real.pi / 2 ∧
    0 ≤ Real.cos (Real.pi * x) ∧ Real.cos (Real.pi * x) ≤ 1 ∧
    0 ≤ Real.sin (Real.pi * x) ∧ Real.sin (Real.pi * x) ≤ 1 ∧
    0 ≤ tlo ∧ 0 ≤ thi ∧ thi ≤ Real.pi ∧
    tlo ≤ Real.pi * x ∧ Real.pi * x ≤ thi ∧
    InNIV (x_iv.1, x_iv.1) ((x_iv.1 : ℝ) / S_nat) ∧
    InNIV (x_iv.2, x_iv.2) ((x_iv.2 : ℝ) / S_nat) ∧
    InNIV (PI_L, PI_L) ((PI_L : ℝ) / S_nat) ∧
    InNIV (PI_H, PI_H) ((PI_H : ℝ) / S_nat) ∧
    InNIV (S_nat, S_nat) (1 : ℝ) := by
  have hx0 : 0 ≤ x := by nlinarith [hx.1, (Nat.cast_nonneg x_iv.1 : (0 : ℝ) ≤ x_iv.1), S_posR]
  have hpigt : (314 : ℝ) / 100 < Real.pi := by linarith [Real.pi_gt_d4]
  have hPI_H_lt : (PI_H : ℝ) / S_nat < 315 / 100 := by unfold PI_H S_nat; norm_num
  have hpx0 : 0 ≤ Real.pi * x := mul_nonneg (by linarith) hx0
  have hpx_pi2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [hx_hi, hpigt]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * x) := by
    rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hpx0 (by linarith [Real.pi_pos]) hpx_pi2
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hpi := inNIV_PI
  have hpt_hi_le : ((x_iv.2 : ℝ) / S_nat) * ((PI_H : ℝ) / S_nat) ≤ Real.pi := by
    have hx5 : (x_iv.2 : ℝ) / S_nat ≤ 5001 / 10000 := (div_le_iff₀ S_posR).mpr (by linarith [hx2_hi])
    have hx0' : 0 ≤ (x_iv.2 : ℝ) / S_nat := div_nonneg (Nat.cast_nonneg _) S_posR.le
    have hp0' : 0 ≤ (PI_H : ℝ) / S_nat := div_nonneg (Nat.cast_nonneg _) S_posR.le
    nlinarith [hPI_H_lt, hpigt]
  have h_pt_hi : Real.pi * x ≤ ((x_iv.2 : ℝ) / S_nat) * ((PI_H : ℝ) / S_nat) := by
    have h3 : x ≤ (x_iv.2 : ℝ) / S_nat := (le_div_iff₀ S_posR).mpr (by linarith [hx.2])
    have h4 : Real.pi ≤ (PI_H : ℝ) / S_nat := (le_div_iff₀ S_posR).mpr (by linarith [hpi.2])
    exact mul_le_mul h4 h3 hx0 (by positivity) |>.trans_eq (by ring)
  have h_pt_lo : ((x_iv.1 : ℝ) / S_nat) * ((PI_L : ℝ) / S_nat) ≤ Real.pi * x := by
    have h3 : (x_iv.1 : ℝ) / S_nat ≤ x := (div_le_iff₀ S_posR).mpr (by linarith [hx.1])
    have h4 : (PI_L : ℝ) / S_nat ≤ Real.pi := (div_le_iff₀ S_posR).mpr (by linarith [hpi.1])
    exact (mul_le_mul h4 h3 (by positivity) (by positivity)).trans_eq' (by ring)
  exact ⟨hpx0, hpx_pi2, hcos_nn, Real.cos_le_one _, hsin_nn, Real.sin_le_one _,
    by positivity, by positivity, hpt_hi_le, h_pt_lo, h_pt_hi,
    ⟨by rw [mul_div_cancel₀ _ S_posR.ne'], by rw [mul_div_cancel₀ _ S_posR.ne']⟩,
    ⟨by rw [mul_div_cancel₀ _ S_posR.ne'], by rw [mul_div_cancel₀ _ S_posR.ne']⟩,
    ⟨by rw [mul_div_cancel₀ _ S_posR.ne'], by rw [mul_div_cancel₀ _ S_posR.ne']⟩,
    ⟨by rw [mul_div_cancel₀ _ S_posR.ne'], by rw [mul_div_cancel₀ _ S_posR.ne']⟩,
    ⟨by simp, by simp⟩⟩

private lemma cosLbN_le {x_iv : NIV} {x : ℝ} (hx : InNIV x_iv x)
    (hx_hi : x ≤ 1 / 2) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000)) :
    (cosLbN x_iv.2 : ℝ) ≤ S_nat * Real.cos (Real.pi * x) := by
  have st := trig_setup hx hx_hi hx2_hi
  rcases st with ⟨hpx0, _, hcos_nn, _, _, _, _, hthi0, hthi_pi, _, h_pt_hi, _, hxpt_hi, _, hPI_ptH, h1_iv⟩
  set thi := ((x_iv.2 : ℝ) / S_nat) * ((PI_H : ℝ) / S_nat)
  have hcos_mono : Real.cos thi ≤ Real.cos (Real.pi * x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hpx0 hthi_pi h_pt_hi
  let t := nMul (x_iv.2, x_iv.2) (PI_H, PI_H)
  let y := nSq t
  let c1 := nDiv (nMul (S_nat, S_nat) y) 2
  let c2 := nDiv (nMul c1 y) 12
  let c3 := nDiv (nMul c2 y) 30
  let c4 := nDiv (nMul c3 y) 56
  let c5 := nDiv (nMul c4 y) 90
  let c6 := nDiv (nMul c5 y) 132
  let c7 := nDiv (nMul c6 y) 182
  have hy : InNIV y (thi ^ 2) := inNIV_nSq (inNIV_nMul hxpt_hi hPI_ptH)
  have hc1 : InNIV c1 (thi ^ 2 / 2) := inNIV_tayStep 2 (by decide) h1_iv hy (by ring)
  have hc2 : InNIV c2 (thi ^ 4 / 24) := inNIV_tayStep 12 (by decide) hc1 hy (by ring)
  have hc3 : InNIV c3 (thi ^ 6 / 720) := inNIV_tayStep 30 (by decide) hc2 hy (by ring)
  have hc4 : InNIV c4 (thi ^ 8 / 40320) := inNIV_tayStep 56 (by decide) hc3 hy (by ring)
  have hc5 : InNIV c5 (thi ^ 10 / 3628800) := inNIV_tayStep 90 (by decide) hc4 hy (by ring)
  have hc6 : InNIV c6 (thi ^ 12 / 479001600) := inNIV_tayStep 132 (by decide) hc5 hy (by ring)
  have hc7 : InNIV c7 (thi ^ 14 / 87178291200) := inNIV_tayStep 182 (by decide) hc6 hy (by ring)
  exact cosLbN_arith c1 c2 c3 c4 c5 c6 c7 hcos_nn hthi0 hcos_mono hc1.2 hc2.1 hc3.2 hc4.1 hc5.2 hc6.1 hc7.2

private lemma cosUbN_le {x_iv : NIV} {x : ℝ} (hx : InNIV x_iv x)
    (hx_hi : x ≤ 1 / 2) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000)) :
    (S_nat : ℝ) * Real.cos (Real.pi * x) ≤ (cosUbN x_iv.1 : ℝ) := by
  have st := trig_setup hx hx_hi hx2_hi
  rcases st with ⟨_, hpx_pi2, hcos_nn, hcos_le1, _, _, htlo0, _, _, h_pt_lo, _, hxpt_lo, _, hPI_ptL, _, h1_iv⟩
  set tlo := ((x_iv.1 : ℝ) / S_nat) * ((PI_L : ℝ) / S_nat)
  have hcos_mono : Real.cos (Real.pi * x) ≤ Real.cos tlo :=
    Real.cos_le_cos_of_nonneg_of_le_pi htlo0 (le_trans hpx_pi2 (by linarith [Real.pi_pos])) h_pt_lo
  let t := nMul (x_iv.1, x_iv.1) (PI_L, PI_L)
  let y := nSq t
  let c1 := nDiv (nMul (S_nat, S_nat) y) 2
  let c2 := nDiv (nMul c1 y) 12
  let c3 := nDiv (nMul c2 y) 30
  let c4 := nDiv (nMul c3 y) 56
  let c5 := nDiv (nMul c4 y) 90
  let c6 := nDiv (nMul c5 y) 132
  let c7 := nDiv (nMul c6 y) 182
  let c8 := nDiv (nMul c7 y) 240
  have hy : InNIV y (tlo ^ 2) := inNIV_nSq (inNIV_nMul hxpt_lo hPI_ptL)
  have hc1 : InNIV c1 (tlo ^ 2 / 2) := inNIV_tayStep 2 (by decide) h1_iv hy (by ring)
  have hc2 : InNIV c2 (tlo ^ 4 / 24) := inNIV_tayStep 12 (by decide) hc1 hy (by ring)
  have hc3 : InNIV c3 (tlo ^ 6 / 720) := inNIV_tayStep 30 (by decide) hc2 hy (by ring)
  have hc4 : InNIV c4 (tlo ^ 8 / 40320) := inNIV_tayStep 56 (by decide) hc3 hy (by ring)
  have hc5 : InNIV c5 (tlo ^ 10 / 3628800) := inNIV_tayStep 90 (by decide) hc4 hy (by ring)
  have hc6 : InNIV c6 (tlo ^ 12 / 479001600) := inNIV_tayStep 132 (by decide) hc5 hy (by ring)
  have hc7 : InNIV c7 (tlo ^ 14 / 87178291200) := inNIV_tayStep 182 (by decide) hc6 hy (by ring)
  have hc8 : InNIV c8 (tlo ^ 16 / 20922789888000) := inNIV_tayStep 240 (by decide) hc7 hy (by ring)
  exact cosUbN_arith c1 c2 c3 c4 c5 c6 c7 c8 hcos_nn hcos_le1 htlo0 hcos_mono hc1.1 hc2.2 hc3.1 hc4.2 hc5.1 hc6.2 hc7.1 hc8.2

private lemma sinLbN_le {x_iv : NIV} {x : ℝ} (hx : InNIV x_iv x)
    (hx_hi : x ≤ 1 / 2) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000)) :
    (sinLbN x_iv.1 : ℝ) ≤ S_nat * Real.sin (Real.pi * x) := by
  have st := trig_setup hx hx_hi hx2_hi
  rcases st with ⟨_, hpx_pi2, _, _, hsin_nn, _, htlo0, _, _, h_pt_lo, _, hxpt_lo, _, hPI_ptL, _, _⟩
  set tlo := ((x_iv.1 : ℝ) / S_nat) * ((PI_L : ℝ) / S_nat)
  have hsin_mono : Real.sin tlo ≤ Real.sin (Real.pi * x) := by
    rw [← Real.cos_pi_div_two_sub tlo, ← Real.cos_pi_div_two_sub (Real.pi * x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  let t := nMul (x_iv.1, x_iv.1) (PI_L, PI_L)
  let y := nSq t
  let s1 := nDiv (nMul t y) 6
  let s2 := nDiv (nMul s1 y) 20
  let s3 := nDiv (nMul s2 y) 42
  let s4 := nDiv (nMul s3 y) 72
  let s5 := nDiv (nMul s4 y) 110
  have ht : InNIV t tlo := inNIV_nMul hxpt_lo hPI_ptL
  have hy : InNIV y (tlo ^ 2) := inNIV_nSq ht
  have hs1 : InNIV s1 (tlo ^ 3 / 6) := inNIV_tayStep 6 (by decide) ht hy (by ring)
  have hs2 : InNIV s2 (tlo ^ 5 / 120) := inNIV_tayStep 20 (by decide) hs1 hy (by ring)
  have hs3 : InNIV s3 (tlo ^ 7 / 5040) := inNIV_tayStep 42 (by decide) hs2 hy (by ring)
  have hs4 : InNIV s4 (tlo ^ 9 / 362880) := inNIV_tayStep 72 (by decide) hs3 hy (by ring)
  have hs5 : InNIV s5 (tlo ^ 11 / 39916800) := inNIV_tayStep 110 (by decide) hs4 hy (by ring)
  exact sinLbN_arith t s1 s2 s3 s4 s5 hsin_nn htlo0 hsin_mono ht.1 hs1.2 hs2.1 hs3.2 hs4.1 hs5.2

private lemma sinUbN_le {x_iv : NIV} {x : ℝ} (hx : InNIV x_iv x)
    (hx_hi : x ≤ 1 / 2) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000)) :
    (S_nat : ℝ) * Real.sin (Real.pi * x) ≤ (sinUbN x_iv.2 : ℝ) := by
  by_cases hcap : SIN_CAP ≤ x_iv.2
  · rw [sinUbN]; split_ifs
    exact mul_le_mul_of_nonneg_left (Real.sin_le_one _) S_posR.le |>.trans_eq (mul_one _)
  · rw [sinUbN]; split_ifs
    have st := trig_setup hx hx_hi hx2_hi
    rcases st with ⟨hpx0, _, _, _, hsin_nn, hsin_le1, _, hthi0, _, _, h_pt_hi, _, hxpt_hi, _, hPI_ptH, _⟩
    set thi := ((x_iv.2 : ℝ) / S_nat) * ((PI_H : ℝ) / S_nat)
    have hthi_lt : (x_iv.2 : ℝ) ≤ S_nat * (49999 / 100000) := by
      have hN : x_iv.2 < SIN_CAP := Nat.lt_of_not_ge hcap
      have hN2 : (x_iv.2 : ℝ) ≤ (SIN_CAP : ℝ) := by exact_mod_cast hN.le
      exact hN2.trans SIN_CAP_le
    have hPI_H_lt : (PI_H : ℝ) / S_nat ≤ 31416 / 10000 := by unfold PI_H S_nat; norm_num
    have hpigt : (314159 : ℝ) / 100000 < Real.pi := by linarith [Real.pi_gt_d6]
    have hthi_pi2 : thi ≤ Real.pi / 2 := by
      have hx5 : (x_iv.2 : ℝ) / S_nat ≤ 49999 / 100000 := (div_le_iff₀ S_posR).mpr (by linarith)
      have hx0' : 0 ≤ (x_iv.2 : ℝ) / S_nat := div_nonneg (Nat.cast_nonneg _) S_posR.le
      have hp0' : 0 ≤ (PI_H : ℝ) / S_nat := div_nonneg (Nat.cast_nonneg _) S_posR.le
      dsimp only [thi]; nlinarith [hPI_H_lt, hpigt]
    have hsin_mono : Real.sin (Real.pi * x) ≤ Real.sin thi := by
      rw [← Real.cos_pi_div_two_sub (Real.pi * x), ← Real.cos_pi_div_two_sub thi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    let t := nMul (x_iv.2, x_iv.2) (PI_H, PI_H)
    let y := nSq t
    let s1 := nDiv (nMul t y) 6
    let s2 := nDiv (nMul s1 y) 20
    let s3 := nDiv (nMul s2 y) 42
    let s4 := nDiv (nMul s3 y) 72
    let s5 := nDiv (nMul s4 y) 110
    let s6 := nDiv (nMul s5 y) 156
    have ht : InNIV t thi := inNIV_nMul hxpt_hi hPI_ptH
    have hy : InNIV y (thi ^ 2) := inNIV_nSq ht
    have hs1 : InNIV s1 (thi ^ 3 / 6) := inNIV_tayStep 6 (by decide) ht hy (by ring)
    have hs2 : InNIV s2 (thi ^ 5 / 120) := inNIV_tayStep 20 (by decide) hs1 hy (by ring)
    have hs3 : InNIV s3 (thi ^ 7 / 5040) := inNIV_tayStep 42 (by decide) hs2 hy (by ring)
    have hs4 : InNIV s4 (thi ^ 9 / 362880) := inNIV_tayStep 72 (by decide) hs3 hy (by ring)
    have hs5 : InNIV s5 (thi ^ 11 / 39916800) := inNIV_tayStep 110 (by decide) hs4 hy (by ring)
    have hs6 : InNIV s6 (thi ^ 13 / 6227020800) := inNIV_tayStep 156 (by decide) hs5 hy (by ring)
    exact sinUbN_arith t s1 s2 s3 s4 s5 s6 hsin_nn hsin_le1 hthi0 hsin_mono ht.2 hs1.1 hs2.2 hs3.1 hs4.2 hs5.1 hs6.2

lemma trig_inNIV {x_iv : NIV} {x : ℝ} (hx : InNIV x_iv x)
    (hx_hi : x ≤ 1 / 2) (hx2_hi : (x_iv.2 : ℝ) ≤ (S_nat : ℝ) * (5001 / 10000)) :
    InNIV (nCos x_iv) (Real.cos (Real.pi * x)) ∧ InNIV (nSin x_iv) (Real.sin (Real.pi * x)) :=
  ⟨⟨cosLbN_le hx hx_hi hx2_hi, cosUbN_le hx hx_hi hx2_hi⟩,
   ⟨sinLbN_le hx hx_hi hx2_hi, sinUbN_le hx hx_hi hx2_hi⟩⟩

end Sphere.Work.M439
