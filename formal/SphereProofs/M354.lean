import SphereTasks.Part3

noncomputable section

open scoped BigOperators

namespace Sphere.Proofs

open Sphere Sphere.Tasks

namespace M354Work

private lemma heron_eq_neg_m353 (a₀ a₁ a₂ q : ℝ) (hsum : a₀ + a₁ + a₂ = 0) :
    let S₀ := a₀ + 2 / 3
    let S₁ := a₁ + 2 / 3
    let S₂ := a₂ + 2 / 3
    let r₀sq := S₀ ^ 2 - 4 * q ^ 2
    let r₁sq := S₁ ^ 2 - 4 * q ^ 2
    let r₂sq := S₂ ^ 2 - 4 * q ^ 2
    let R2 := a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2
    r₀sq ^ 2 + r₁sq ^ 2 + r₂sq ^ 2 - 2 * (r₀sq * r₁sq + r₁sq * r₂sq + r₂sq * r₀sq) =
      -(3 * (4 * q ^ 2 - 4 / 9) ^ 2 - (8 / 3 + 8 * q ^ 2) * R2 - 16 * (a₀ * a₁ * a₂)) := by
  have h1 : a₂ = -(a₀ + a₁) := by linarith only [hsum]
  dsimp only
  rw [h1]
  ring

private lemma sq_three_le_two_R2 (a₀ a₁ a₂ : ℝ) (hsum : a₀ + a₁ + a₂ = 0) :
    3 * a₀ ^ 2 ≤ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) := by
  have ha0 : a₀ = -(a₁ + a₂) := by linarith only [hsum]
  have hid : 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) - 3 * a₀ ^ 2 = (a₁ - a₂) ^ 2 := by
    rw [ha0]; ring
  linarith only [hid, sq_nonneg (a₁ - a₂)]

private lemma max_six_sq_ge_R2 (a₀ a₁ a₂ : ℝ) (hsum : a₀ + a₁ + a₂ = 0)
    (h1 : a₁ ≤ a₀) (h2 : a₂ ≤ a₀) :
    a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 ≤ 6 * a₀ ^ 2 := by
  have hmul : 0 ≤ (a₀ - a₁) * (a₀ - a₂) := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hid : 6 * a₀ ^ 2 - (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) =
      2 * (a₀ - a₁) * (a₀ - a₂) + (a₀ + a₁ + a₂) * (3 * a₀ - a₁ - a₂) := by ring
  rw [hsum, zero_mul, add_zero] at hid
  linarith only [hmul, hid]

private lemma prod_eq_cube_sub_half (a₀ a₁ a₂ : ℝ) (hsum : a₀ + a₁ + a₂ = 0) :
    a₀ * a₁ * a₂ = a₀ ^ 3 - a₀ * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) / 2 := by
  have h1 : a₂ = -(a₀ + a₁) := by linarith only [hsum]
  rw [h1]
  ring

private lemma heron_factor (x y z : ℝ) :
    (x ^ 2) ^ 2 + (y ^ 2) ^ 2 + (z ^ 2) ^ 2 -
        2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) =
      -(x + y + z) * (x + y - z) * (x - y + z) * (-x + y + z) := by
  ring

private lemma sqMin_gt_quarter : (1 / 4 : ℝ) < sqMin := by
  dsimp [sqMin]
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hsq2_lt]

private lemma sqMin_lt_bound : sqMin < 27 / 100 := by
  dsimp [sqMin]
  have hsq2_gt : 73 / 54 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hsq2_gt]

private lemma bound_lt_jointQ : (27 / 100 : ℝ) < jointQ := by
  dsimp [jointQ]
  have hsq17_gt : 408 / 100 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [hsq17_gt]

private lemma jointQ_lt_third : jointQ < 1 / 3 := by
  dsimp [jointQ]
  have hsq17_lt : Real.sqrt 17 < 13 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith only [hsq17_lt]

private lemma sqMin_poly : 7 * sqMin ^ 2 + 2 * sqMin - 1 = 0 := by
  dsimp [sqMin]
  have hne : 1 + 2 * Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hne]
  linear_combination -4 * hsq2

private lemma sq_poly_nonneg_of_sqMin_le {q : ℝ} (hq : sqMin ≤ q) :
    0 ≤ 7 * q ^ 2 + 2 * q - 1 := by
  have hid : 7 * q ^ 2 + 2 * q - 1 =
      (q - sqMin) * (7 * q + 7 * sqMin + 2) + (7 * sqMin ^ 2 + 2 * sqMin - 1) := by ring
  rw [sqMin_poly, add_zero] at hid
  have hpos1 : 0 ≤ q - sqMin := sub_nonneg.mpr hq
  have hpos2 : 0 ≤ 7 * q + 7 * sqMin + 2 := by
    have := sqMin_gt_quarter
    linarith only [this, hq]
  rw [hid]
  exact mul_nonneg hpos1 hpos2

private lemma eq_sqMin_of_poly_zero {q : ℝ} (hq : sqMin ≤ q) (h0 : 7 * q ^ 2 + 2 * q - 1 = 0) :
    q = sqMin := by
  have hid : 7 * q ^ 2 + 2 * q - 1 =
      (q - sqMin) * (7 * q + 7 * sqMin + 2) + (7 * sqMin ^ 2 + 2 * sqMin - 1) := by ring
  rw [sqMin_poly, add_zero, h0] at hid
  have hpos2 : 7 * q + 7 * sqMin + 2 ≠ 0 := by
    have := sqMin_gt_quarter
    linarith only [this, hq]
  rcases mul_eq_zero.mp hid.symm with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hpos2

private lemma abs_sum_tri (Δ₀ Δ₁ Δ₂ : ℝ) (hsum : Δ₀ + Δ₁ + Δ₂ = 0) :
    |Δ₀| = |Δ₁| + |Δ₂| ∨ |Δ₁| = |Δ₀| + |Δ₂| ∨ |Δ₂| = |Δ₀| + |Δ₁| := by
  rcases le_total 0 Δ₀ with h0 | h0 <;> rcases le_total 0 Δ₁ with h1 | h1 <;>
    rcases le_total 0 Δ₂ with h2 | h2
  · have : Δ₀ = 0 := by linarith only [hsum, h0, h1, h2]
    have : Δ₁ = 0 := by linarith only [hsum, h0, h1, h2]
    have : Δ₂ = 0 := by linarith only [hsum, h0, h1, h2]
    left; simp [*]
  · right; right; rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos h2]; linarith only [hsum]
  · right; left; rw [abs_of_nonneg h0, abs_of_nonpos h1, abs_of_nonneg h2]; linarith only [hsum]
  · left; rw [abs_of_nonneg h0, abs_of_nonpos h1, abs_of_nonpos h2]; linarith only [hsum]
  · left; rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonneg h2]; linarith only [hsum]
  · right; left; rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonpos h2]; linarith only [hsum]
  · right; right; rw [abs_of_nonpos h0, abs_of_nonpos h1, abs_of_nonneg h2]; linarith only [hsum]
  · have : Δ₀ = 0 := by linarith only [hsum, h0, h1, h2]
    have : Δ₁ = 0 := by linarith only [hsum, h0, h1, h2]
    have : Δ₂ = 0 := by linarith only [hsum, h0, h1, h2]
    left; simp [*]

private lemma zero_delta_of_r_eq_sum {r₀ r₁ r₂ δ₀ δ₁ δ₂ Δ₀ Δ₁ Δ₂ : ℝ}
    (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hr_eq : r₀ = r₁ + r₂)
    (hδ0 : 0 ≤ δ₀) (hδ1 : 0 ≤ δ₁) (hδ2 : 0 ≤ δ₂)
    (htri0 : δ₀ ≤ δ₁ + δ₂) (htri1 : δ₁ ≤ δ₀ + δ₂) (htri2 : δ₂ ≤ δ₀ + δ₁)
    (hΔ_sum : Δ₀ + Δ₁ + Δ₂ = 0)
    (hL0 : Δ₀ ^ 2 = r₀ ^ 2 + 4 * δ₀)
    (hL1 : Δ₁ ^ 2 = r₁ ^ 2 + 4 * δ₁)
    (hL2 : Δ₂ ^ 2 = r₂ ^ 2 + 4 * δ₂) :
    δ₀ = 0 ∧ δ₁ = 0 ∧ δ₂ = 0 := by
  have hr0 : 0 < r₀ := by linarith only [hr1, hr2, hr_eq]
  have hge0 : r₀ ≤ |Δ₀| := by
    rw [← Real.sqrt_sq hr0.le, ← Real.sqrt_sq (abs_nonneg Δ₀), sq_abs, hL0]
    exact Real.sqrt_le_sqrt (by linarith only [hδ0])
  have hge1 : r₁ ≤ |Δ₁| := by
    rw [← Real.sqrt_sq hr1.le, ← Real.sqrt_sq (abs_nonneg Δ₁), sq_abs, hL1]
    exact Real.sqrt_le_sqrt (by linarith only [hδ1])
  have hge2 : r₂ ≤ |Δ₂| := by
    rw [← Real.sqrt_sq hr2.le, ← Real.sqrt_sq (abs_nonneg Δ₂), sq_abs, hL2]
    exact Real.sqrt_le_sqrt (by linarith only [hδ2])
  rcases abs_sum_tri Δ₀ Δ₁ Δ₂ hΔ_sum with h | h | h
  · have hsq : |Δ₀| ^ 2 = |Δ₁| ^ 2 + 2 * (|Δ₁| * |Δ₂|) + |Δ₂| ^ 2 := by rw [h]; ring
    rw [sq_abs, sq_abs, sq_abs, hL0, hL1, hL2, hr_eq] at hsq
    have hprod_le : |Δ₁| * |Δ₂| ≤ r₁ * r₂ := by nlinarith only [hsq, htri0]
    have hprod_ge : r₁ * r₂ ≤ |Δ₁| * |Δ₂| := mul_le_mul hge1 hge2 hr2.le (abs_nonneg Δ₁)
    have hprod_eq : |Δ₁| * |Δ₂| = r₁ * r₂ := le_antisymm hprod_le hprod_ge
    have hprod_sq : (r₁ ^ 2 + 4 * δ₁) * (r₂ ^ 2 + 4 * δ₂) = r₁ ^ 2 * r₂ ^ 2 := by
      calc (r₁ ^ 2 + 4 * δ₁) * (r₂ ^ 2 + 4 * δ₂) = |Δ₁| ^ 2 * |Δ₂| ^ 2 := by
            rw [sq_abs, sq_abs, hL1, hL2]
        _ = (|Δ₁| * |Δ₂|) ^ 2 := by ring
        _ = (r₁ * r₂) ^ 2 := by rw [hprod_eq]
        _ = r₁ ^ 2 * r₂ ^ 2 := by ring
    have hsum_zero : 4 * r₁ ^ 2 * δ₂ + 4 * r₂ ^ 2 * δ₁ + 16 * δ₁ * δ₂ = 0 := by
      linarith only [hprod_sq]
    have h40 : 0 ≤ 4 * r₂ ^ 2 * δ₁ := by positivity
    have h41 : 0 ≤ 4 * r₁ ^ 2 * δ₂ := by positivity
    have h42 : 0 ≤ 16 * δ₁ * δ₂ := by positivity
    have hterm1 : 4 * r₂ ^ 2 * δ₁ = 0 := by linarith only [hsum_zero, h40, h41, h42]
    have hδ1_0 : δ₁ = 0 := (mul_eq_zero.mp hterm1).resolve_left (by positivity)
    simp only [hδ1_0, mul_zero, zero_mul, add_zero] at hsum_zero
    have hδ2_0 : δ₂ = 0 := (mul_eq_zero.mp hsum_zero).resolve_left (by positivity)
    have hδ0_0 : δ₀ = 0 := by linarith only [hδ0, htri0, hδ1_0, hδ2_0]
    exact ⟨hδ0_0, hδ1_0, hδ2_0⟩
  · have hsq : |Δ₁| ^ 2 = |Δ₀| ^ 2 + 2 * (|Δ₀| * |Δ₂|) + |Δ₂| ^ 2 := by rw [h]; ring
    rw [sq_abs, sq_abs, sq_abs, hL0, hL1, hL2, hr_eq] at hsq
    have hmul_pos : 0 < |Δ₀| * |Δ₂| := mul_pos (lt_of_lt_of_le hr0 hge0) (lt_of_lt_of_le hr2 hge2)
    exfalso
    nlinarith only [hsq, htri1, hr1, hr2, hmul_pos]
  · have hsq : |Δ₂| ^ 2 = |Δ₀| ^ 2 + 2 * (|Δ₀| * |Δ₁|) + |Δ₁| ^ 2 := by rw [h]; ring
    rw [sq_abs, sq_abs, sq_abs, hL0, hL1, hL2, hr_eq] at hsq
    have hmul_pos : 0 < |Δ₀| * |Δ₁| := mul_pos (lt_of_lt_of_le hr0 hge0) (lt_of_lt_of_le hr1 hge1)
    exfalso
    nlinarith only [hsq, htri2, hr1, hr2, hmul_pos]

private lemma diff23_D_eq (q : ℝ) (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0) :
    (2 / 3 - 2 * q) ^ 2 - boundD q / 12 =
      (7 * q ^ 2 + 2 * q - 1) ^ 2 / (3 * (1 + q) ^ 2 * (1 + 2 * q)) := by
  dsimp [boundD]
  field_simp [hq1, hq2]
  ring

private lemma six_A_D_eq (q : ℝ) (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0) :
    6 * ((1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3) ^ 2 - boundD q / 8 =
      q * (3 * q + 1) ^ 2 * (7 * q ^ 2 + 2 * q - 1) / ((1 + q) ^ 2 * (1 + 2 * q)) := by
  have hA : (1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3 =
      (3 * (1 + q) ^ 2 + 12 * q ^ 2 - 4 * (1 + q)) / (6 * (1 + q)) := by
    field_simp [hq1]; ring
  have hq2' : 1 + q * 2 ≠ 0 := by rw [mul_comm q 2]; exact hq2
  rw [hA]
  dsimp [boundD]
  field_simp [hq1, hq2, hq2']
  ring

private lemma heron_D_eq (q : ℝ) (hq1 : 1 + q ≠ 0) (hq2 : 1 + 2 * q ≠ 0) :
    3 * (4 * q ^ 2 - 4 / 9) ^ 2 - 16 * ((1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3) ^ 3 =
      (8 / 3 + 8 * q ^ 2 - 8 * ((1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3)) * (boundD q / 8) := by
  have hA : (1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3 =
      (3 * (1 + q) ^ 2 + 12 * q ^ 2 - 4 * (1 + q)) / (6 * (1 + q)) := by
    field_simp [hq1]; ring
  have hq2' : 1 + q * 2 ≠ 0 := by rw [mul_comm q 2]; exact hq2
  rw [hA]
  dsimp [boundD]
  field_simp [hq1, hq2, hq2']
  ring

private lemma fin3_ne_pair (f : Fin 3 → ℝ) (i j : Fin 3) (hji : j ≠ i) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ f i + f j + f k = f 0 + f 1 + f 2 ∧
      f i ^ 2 + f j ^ 2 + f k ^ 2 = f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 := by
  have hc3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl
  · exact absurd rfl hji
  · exact ⟨2, by decide, by decide, by ring, by ring⟩
  · exact ⟨1, by decide, by decide, by ring, by ring⟩
  · exact ⟨2, by decide, by decide, by ring, by ring⟩
  · exact absurd rfl hji
  · exact ⟨0, by decide, by decide, by ring, by ring⟩
  · exact ⟨1, by decide, by decide, by ring, by ring⟩
  · exact ⟨0, by decide, by decide, by ring, by ring⟩
  · exact absurd rfl hji

private lemma heron_Z_eq (q : ℝ) :
    let A := 1 / 3 - 3 * q ^ 2
    3 * (4 * q ^ 2 - 4 / 9) ^ 2 - 16 * A ^ 3 =
      (8 / 3 + 8 * q ^ 2 - 8 * A) * (boundZ q / 8) := by
  dsimp only [boundZ]
  ring

private lemma m354_case_pos (u v : Fin 3 → ℝ) (q : ℝ)
    (hu_sum : ∑ i : Fin 3, u i = 1) (hv_sum : ∑ i : Fin 3, v i = 1)
    (hδ_nn : ∀ i : Fin 3, 0 ≤ q ^ 2 - u i * v i)
    (hδ_tri : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      (q ^ 2 - u i * v i) ≤ (q ^ 2 - u j * v j) + (q ^ 2 - u k * v k))
    (hm353_eq : let a : Fin 3 → ℝ := fun i => u i + v i - 2 / 3
      3 * (4 * q ^ 2 - 4 / 9) ^ 2 - (8 / 3 + 8 * q ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) -
        16 * (a 0 * a 1 * a 2) = 0)
    (hr_pos : ∀ i : Fin 3, 0 < Real.sqrt ((u i + v i) ^ 2 - 4 * q ^ 2))
    (hr_sq : ∀ i : Fin 3, Real.sqrt ((u i + v i) ^ 2 - 4 * q ^ 2) ^ 2 = (u i + v i) ^ 2 - 4 * q ^ 2) :
    ∀ i : Fin 3, u i * v i = q ^ 2 := by
  let a : Fin 3 → ℝ := fun i => u i + v i - 2 / 3
  have ha_sum : a 0 + a 1 + a 2 = 0 := by
    have hu := hu_sum
    have hv := hv_sum
    rw [Fin.sum_univ_three] at hu hv
    dsimp [a]
    linarith only [hu, hv]
  let S : Fin 3 → ℝ := fun i => u i + v i
  have hS_eq : ∀ i : Fin 3, S i = a i + 2 / 3 := fun i => by dsimp [S, a]; ring
  let r : Fin 3 → ℝ := fun i => Real.sqrt (S i ^ 2 - 4 * q ^ 2)
  have hr_pos' : ∀ i : Fin 3, 0 < r i := fun i => hr_pos i
  have hr_sq' : ∀ i : Fin 3, r i ^ 2 = S i ^ 2 - 4 * q ^ 2 := fun i => hr_sq i
  dsimp only at hm353_eq
  have hheron0 :
      r 0 ^ 4 + r 1 ^ 4 + r 2 ^ 4 - 2 * (r 0 ^ 2 * r 1 ^ 2 + r 1 ^ 2 * r 2 ^ 2 + r 2 ^ 2 * r 0 ^ 2) = 0 := by
    have hid := heron_eq_neg_m353 (a 0) (a 1) (a 2) q ha_sum
    dsimp only at hid
    rw [hm353_eq, neg_zero] at hid
    simp only [← hS_eq 0, ← hS_eq 1, ← hS_eq 2, ← hr_sq' 0, ← hr_sq' 1, ← hr_sq' 2] at hid
    linarith only [hid, show (r 0 ^ 2) ^ 2 = r 0 ^ 4 by ring,
      show (r 1 ^ 2) ^ 2 = r 1 ^ 4 by ring, show (r 2 ^ 2) ^ 2 = r 2 ^ 4 by ring]
  have hfac : -(r 0 + r 1 + r 2) * (r 0 + r 1 - r 2) * (r 0 - r 1 + r 2) * (-r 0 + r 1 + r 2) = 0 := by
    have hf := heron_factor (r 0) (r 1) (r 2)
    linarith only [hf, hheron0]
  let Δ : Fin 3 → ℝ := fun i => u i - v i
  have hΔ_sum : Δ 0 + Δ 1 + Δ 2 = 0 := by
    have hu := hu_sum
    have hv := hv_sum
    rw [Fin.sum_univ_three] at hu hv
    dsimp [Δ]
    linarith only [hu, hv]
  have hL : ∀ i : Fin 3, Δ i ^ 2 = r i ^ 2 + 4 * (q ^ 2 - u i * v i) := by
    intro i
    rw [hr_sq' i]
    dsimp [Δ, S]
    ring
  have hsum_pos : r 0 + r 1 + r 2 ≠ 0 := by linarith only [hr_pos' 0, hr_pos' 1, hr_pos' 2]
  have hzero_all : (q ^ 2 - u 0 * v 0) = 0 ∧ (q ^ 2 - u 1 * v 1) = 0 ∧ (q ^ 2 - u 2 * v 2) = 0 := by
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | hr2_sum
        · exact absurd (by linarith only [h0]) hsum_pos
        · have hr_eq : r 2 = r 0 + r 1 := by linarith only [hr2_sum]
          obtain ⟨h2, h0, h1⟩ := zero_delta_of_r_eq_sum (hr_pos' 0) (hr_pos' 1) hr_eq
            (hδ_nn 2) (hδ_nn 0) (hδ_nn 1)
            (hδ_tri 2 0 1 (by decide) (by decide) (by decide))
            (hδ_tri 0 2 1 (by decide) (by decide) (by decide))
            (hδ_tri 1 2 0 (by decide) (by decide) (by decide))
            (by linarith only [hΔ_sum]) (hL 2) (hL 0) (hL 1)
          exact ⟨h0, h1, h2⟩
      · have hr_eq : r 1 = r 0 + r 2 := by linarith only [h2]
        obtain ⟨h1, h0, h2⟩ := zero_delta_of_r_eq_sum (hr_pos' 0) (hr_pos' 2) hr_eq
          (hδ_nn 1) (hδ_nn 0) (hδ_nn 2)
          (hδ_tri 1 0 2 (by decide) (by decide) (by decide))
          (hδ_tri 0 1 2 (by decide) (by decide) (by decide))
          (hδ_tri 2 1 0 (by decide) (by decide) (by decide))
          (by linarith only [hΔ_sum]) (hL 1) (hL 0) (hL 2)
        exact ⟨h0, h1, h2⟩
    · have hr_eq : r 0 = r 1 + r 2 := by linarith only [h3]
      exact zero_delta_of_r_eq_sum (hr_pos' 1) (hr_pos' 2) hr_eq
        (hδ_nn 0) (hδ_nn 1) (hδ_nn 2)
        (hδ_tri 0 1 2 (by decide) (by decide) (by decide))
        (hδ_tri 1 0 2 (by decide) (by decide) (by decide))
        (hδ_tri 2 0 1 (by decide) (by decide) (by decide))
        hΔ_sum (hL 0) (hL 1) (hL 2)
  intro i
  have hc3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl
  · exact (sub_eq_zero.mp hzero_all.1).symm
  · exact (sub_eq_zero.mp hzero_all.2.1).symm
  · exact (sub_eq_zero.mp hzero_all.2.2).symm

end M354Work
open M354Work

theorem verifiedM354 (hM353 : M353) : M354 := by
  intro u v q hq_lo hq_hi hbd hR_le
  have hq_pos : 0 < q := lt_of_lt_of_le (by linarith only [sqMin_gt_quarter]) hq_lo
  have hq1_ne : 1 + q ≠ 0 := by linarith only [hq_pos]
  have hq2_ne : 1 + 2 * q ≠ 0 := by linarith only [hq_pos]
  rcases hbd with ⟨hu_sum, hv_sum, huv_loc, huv_tri⟩
  let a : Fin 3 → ℝ := fun i => u i + v i - 2 / 3
  let R2 : ℝ := blockRadius u v
  have ha_sum : a 0 + a 1 + a 2 = 0 := by
    have hu := hu_sum
    have hv := hv_sum
    rw [Fin.sum_univ_three] at hu hv
    dsimp [a]
    linarith only [hu, hv]
  have hR2_def : R2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    dsimp [R2, blockRadius, a]
    rw [Fin.sum_univ_three]
  have ha_sq_bound : ∀ i : Fin 3, 3 * a i ^ 2 ≤ 2 * R2 := by
    intro i
    rw [hR2_def]
    fin_cases i <;> dsimp
    · exact sq_three_le_two_R2 (a 0) (a 1) (a 2) ha_sum
    · have h := sq_three_le_two_R2 (a 1) (a 0) (a 2) (by linarith only [ha_sum])
      linarith only [h]
    · have h := sq_three_le_two_R2 (a 2) (a 0) (a 1) (by linarith only [ha_sum])
      linarith only [h]
  have hS_ge : ∀ i : Fin 3, 2 * q ≤ u i + v i := by
    intro i
    have h12 : 12 * a i ^ 2 ≤ blockBound q := by linarith only [ha_sq_bound i, hR_le]
    have h23_pos : 0 < 2 / 3 - 2 * q := by linarith only [hq_hi]
    by_cases hqJ : q ≤ jointQ
    · simp only [blockBound, hqJ, ↓reduceIte] at h12
      have hdiff := diff23_D_eq q hq1_ne hq2_ne
      have hden : 0 < 3 * (1 + q) ^ 2 * (1 + 2 * q) := by positivity
      have hdiff_nn : 0 ≤ (2 / 3 - 2 * q) ^ 2 - boundD q / 12 := by
        rw [hdiff]
        exact div_nonneg (sq_nonneg _) hden.le
      have hsq : a i ^ 2 ≤ (2 / 3 - 2 * q) ^ 2 := by linarith only [h12, hdiff_nn]
      have hlo : -(2 / 3 - 2 * q) ≤ a i := by
        have habs := (abs_le_of_sq_le_sq' hsq h23_pos.le).1
        exact habs
      dsimp [a] at hlo
      linarith only [hlo]
    · simp only [blockBound, hqJ, ↓reduceIte] at h12
      have hZ_pos : 0 < 1 / 3 - 3 * q ^ 2 := by nlinarith only [hq_pos, hq_hi]
      have hZ_sq : a i ^ 2 ≤ (1 / 3 - 3 * q ^ 2) ^ 2 := by
        dsimp [boundZ] at h12
        linarith only [h12]
      have hlo : -(1 / 3 - 3 * q ^ 2) ≤ a i := (abs_le_of_sq_le_sq' hZ_sq hZ_pos.le).1
      have hcomp : 1 / 3 - 3 * q ^ 2 ≤ 2 / 3 - 2 * q := by
        linarith only [sq_nonneg (q - 1 / 3)]
      dsimp [a] at hlo
      linarith only [hlo, hcomp]
  have hm353 := hM353 u v q hq_pos ⟨hu_sum, hv_sum, huv_loc, huv_tri⟩ hS_ge
  rw [Fin.prod_univ_three] at hm353
  change 3 * (4 * q ^ 2 - 4 / 9) ^ 2 - (8 / 3 + 8 * q ^ 2) * R2 - 16 * (a 0 * a 1 * a 2) ≤ 0 at hm353
  let A : ℝ := if q ≤ jointQ then (1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3 else 1 / 3 - 3 * q ^ 2
  have hA_pos : 0 < A := by
    by_cases hqJ : q ≤ jointQ
    · simp only [A, hqJ, ↓reduceIte]
      have hpoly := sq_poly_nonneg_of_sqMin_le hq_lo
      have hnum : 0 < 15 * q ^ 2 + 2 * q - 1 := by nlinarith only [hq_pos, hpoly]
      have hid : (1 + q) / 2 + q ^ 2 / ((1 + q) / 2) - 2 / 3 = (15 * q ^ 2 + 2 * q - 1) / (6 * (1 + q)) := by
        field_simp [hq1_ne]; ring
      rw [hid]
      exact div_pos hnum (by positivity)
    · simp only [A, hqJ, ↓reduceIte]
      nlinarith only [hq_pos, hq_hi]
  have hA_bound : ∀ i : Fin 3, a i ≤ A := by
    intro i
    by_cases hqJ : q ≤ jointQ
    · simp only [A, hqJ, ↓reduceIte]
      set t := (1 + q) / 2
      have ht_pos : 0 < t := by positivity
      have hloc := huv_loc i
      have hu_hi : u i ≤ t := hloc.1.2
      have hv_hi : v i ≤ t := hloc.2.1.2
      have huv_prod : u i * v i ≤ q ^ 2 := hloc.2.2
      have hmul : 0 ≤ (t - u i) * (t - v i) := mul_nonneg (sub_nonneg.mpr hu_hi) (sub_nonneg.mpr hv_hi)
      have hsum_t : t * (u i + v i) ≤ t ^ 2 + q ^ 2 := by linarith only [hmul, huv_prod]
      have hdiv : u i + v i ≤ t + q ^ 2 / t := by
        rw [← sub_nonneg]
        have hid : t + q ^ 2 / t - (u i + v i) = (t ^ 2 + q ^ 2 - t * (u i + v i)) / t := by
          field_simp [ht_pos.ne']
        rw [hid]
        exact div_nonneg (by linarith only [hsum_t]) ht_pos.le
      dsimp [a]
      linarith only [hdiv]
    · simp only [A, hqJ, ↓reduceIte]
      have h12 : 12 * a i ^ 2 ≤ blockBound q := by linarith only [ha_sq_bound i, hR_le]
      simp only [blockBound, hqJ, ↓reduceIte, boundZ] at h12
      have hZ_sq : a i ^ 2 ≤ (1 / 3 - 3 * q ^ 2) ^ 2 := by linarith only [h12]
      have hZ_pos : 0 < 1 / 3 - 3 * q ^ 2 := by nlinarith only [hq_pos, hq_hi]
      exact (abs_le_of_sq_le_sq' hZ_sq hZ_pos.le).2
  have h6A2_ge : blockBound q / 8 ≤ 6 * A ^ 2 := by
    by_cases hqJ : q ≤ jointQ
    · simp only [blockBound, A, hqJ, ↓reduceIte]
      rw [← sub_nonneg, six_A_D_eq q hq1_ne hq2_ne]
      have hpoly := sq_poly_nonneg_of_sqMin_le hq_lo
      exact div_nonneg (mul_nonneg (mul_nonneg hq_pos.le (sq_nonneg _)) hpoly) (by positivity)
    · simp only [blockBound, A, hqJ, ↓reduceIte, boundZ]
      nlinarith only [sq_nonneg (1 / 3 - 3 * q ^ 2)]
  have hcoeff_pos : 0 < 8 / 3 + 8 * q ^ 2 - 8 * A := by
    by_cases hqJ : q ≤ jointQ
    · simp only [A, hqJ, ↓reduceIte]
      have ht_ub : (1 + q) / 2 < 2 / 3 := by linarith only [hq_hi]
      have hq_ub : q ^ 2 / ((1 + q) / 2) < 2 / 9 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith only [hq_pos, hq_hi]
      linarith only [ht_ub, hq_ub, sq_nonneg q]
    · simp only [A, hqJ, ↓reduceIte]
      nlinarith only [hq_pos]
  have hi0 : ∃ i₀ : Fin 3, ∀ i : Fin 3, a i ≤ a i₀ := by
    rcases le_total (a 0) (a 1) with h01 | h10
    · rcases le_total (a 1) (a 2) with h12 | h21
      · exact ⟨2, fun i => by fin_cases i <;> dsimp <;> linarith only [h01, h12]⟩
      · exact ⟨1, fun i => by fin_cases i <;> dsimp <;> linarith only [h01, h21]⟩
    · rcases le_total (a 0) (a 2) with h02 | h20
      · exact ⟨2, fun i => by fin_cases i <;> dsimp <;> linarith only [h10, h02]⟩
      · exact ⟨0, fun i => by fin_cases i <;> dsimp <;> linarith only [h10, h20]⟩
  rcases hi0 with ⟨i₀, hi₀_max⟩
  let x := a i₀
  have hx_nn : 0 ≤ x := by
    have h0 := hi₀_max 0
    have h1 := hi₀_max 1
    have h2 := hi₀_max 2
    linarith only [ha_sum, h0, h1, h2]
  have hx_le_A : x ≤ A := hA_bound i₀
  have hR2_le_6x2 : R2 ≤ 6 * x ^ 2 := by
    change R2 ≤ 6 * a i₀ ^ 2
    rw [hR2_def]
    fin_cases i₀ <;> dsimp
    · exact max_six_sq_ge_R2 (a 0) (a 1) (a 2) ha_sum (hi₀_max 1) (hi₀_max 2)
    · have h := max_six_sq_ge_R2 (a 1) (a 0) (a 2) (by linarith only [ha_sum]) (hi₀_max 0) (hi₀_max 2)
      linarith only [h]
    · have h := max_six_sq_ge_R2 (a 2) (a 0) (a 1) (by linarith only [ha_sum]) (hi₀_max 0) (hi₀_max 1)
      linarith only [h]
  have hprod_x : a 0 * a 1 * a 2 = x ^ 3 - x * R2 / 2 := by
    change a 0 * a 1 * a 2 = a i₀ ^ 3 - a i₀ * R2 / 2
    rw [hR2_def]
    fin_cases i₀ <;> dsimp
    · exact prod_eq_cube_sub_half (a 0) (a 1) (a 2) ha_sum
    · have h := prod_eq_cube_sub_half (a 1) (a 0) (a 2) (by linarith only [ha_sum])
      linarith only [h]
    · have h := prod_eq_cube_sub_half (a 2) (a 0) (a 1) (by linarith only [ha_sum])
      linarith only [h]
  have hcub_diff : A ^ 3 - A * R2 / 2 - (x ^ 3 - x * R2 / 2) =
      (A - x) * (A ^ 2 + A * x + x ^ 2 - R2 / 2) := by ring
  have hcub_fac_nn : 0 ≤ A ^ 2 + A * x + x ^ 2 - R2 / 2 := by
    nlinarith only [hA_pos, hx_nn, hx_le_A, hR2_le_6x2]
  have hcub_le : a 0 * a 1 * a 2 ≤ A ^ 3 - A * R2 / 2 := by
    rw [hprod_x, ← sub_nonneg, hcub_diff]
    exact mul_nonneg (sub_nonneg.mpr hx_le_A) hcub_fac_nn
  have hheron_A : 3 * (4 * q ^ 2 - 4 / 9) ^ 2 - 16 * A ^ 3 =
      (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8) := by
    by_cases hqJ : q ≤ jointQ
    · simp only [blockBound, A, hqJ, ↓reduceIte]
      exact heron_D_eq q hq1_ne hq2_ne
    · simp only [blockBound, A, hqJ, ↓reduceIte]
      exact heron_Z_eq q
  have hlhs : (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8 - R2) =
      3 * (4 * q ^ 2 - 4 / 9) ^ 2 - (8 / 3 + 8 * q ^ 2) * R2 - 16 * (A ^ 3 - A * R2 / 2) := by
    linarith only [hheron_A, show (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8 - R2) =
      (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8) - (8 / 3 + 8 * q ^ 2 - 8 * A) * R2 by ring]
  have hsum_nonpos : (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8 - R2) +
      16 * ((A ^ 3 - A * R2 / 2) - a 0 * a 1 * a 2) ≤ 0 :=
    by linarith only [hm353, hlhs,
      show 16 * ((A ^ 3 - A * R2 / 2) - a 0 * a 1 * a 2) =
        16 * (A ^ 3 - A * R2 / 2) - 16 * (a 0 * a 1 * a 2) by ring]
  have hgap_nn : 0 ≤ (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8 - R2) :=
    mul_nonneg hcoeff_pos.le (by linarith only [hR_le])
  have hcub_gap_nn : 0 ≤ 16 * ((A ^ 3 - A * R2 / 2) - a 0 * a 1 * a 2) := by
    linarith only [hcub_le, show 16 * ((A ^ 3 - A * R2 / 2) - a 0 * a 1 * a 2) =
      16 * (A ^ 3 - A * R2 / 2) - 16 * (a 0 * a 1 * a 2) by ring]
  have hgap0 : (8 / 3 + 8 * q ^ 2 - 8 * A) * (blockBound q / 8 - R2) = 0 := by
    linarith only [hsum_nonpos, hgap_nn, hcub_gap_nn]
  have hcub_zero : (A ^ 3 - A * R2 / 2) - a 0 * a 1 * a 2 = 0 := by
    linarith only [hsum_nonpos, hgap_nn, hcub_gap_nn]
  have hR2_eq : 8 * R2 = blockBound q := by
    have h := (mul_eq_zero.mp hgap0).resolve_left hcoeff_pos.ne'
    linarith only [h]
  refine ⟨hR2_eq, ?_⟩
  have hm353_eq : 3 * (4 * q ^ 2 - 4 / 9) ^ 2 - (8 / 3 + 8 * q ^ 2) * R2 - 16 * (a 0 * a 1 * a 2) = 0 := by
    linarith only [hlhs, hgap0, hcub_zero]
  have hx_eq_A : x = A := by
    have hcub0 : (A - x) * (A ^ 2 + A * x + x ^ 2 - R2 / 2) = 0 := by
      linarith only [hcub_zero, hprod_x, hcub_diff]
    rcases mul_eq_zero.mp hcub0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · by_cases hxa : x = A
      · exact hxa
      · have hlt : x < A := lt_of_le_of_ne hx_le_A hxa
        exfalso
        nlinarith only [h, hA_pos, hx_nn, hlt, hR2_le_6x2]
  let δ : Fin 3 → ℝ := fun i => q ^ 2 - u i * v i
  have hδ_nn : ∀ i : Fin 3, 0 ≤ δ i := fun i => sub_nonneg.mpr (huv_loc i).2.2
  have hδ_tri : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → δ i ≤ δ j + δ k := by
    intro i j k hij hjk hki
    have htri := huv_tri j k i hjk hki hij
    dsimp [δ]
    linarith only [htri]
  have hδ_zero_of_A : q ≤ jointQ → ∀ i : Fin 3, a i = A → δ i = 0 := by
    intro hqJ i hai
    simp only [A, hqJ, ↓reduceIte] at hai
    set t := (1 + q) / 2
    have ht_pos : 0 < t := by positivity
    have hmul : 0 ≤ (t - u i) * (t - v i) :=
      mul_nonneg (sub_nonneg.mpr (huv_loc i).1.2) (sub_nonneg.mpr (huv_loc i).2.1.2)
    have hsum : u i + v i = t + q ^ 2 / t := by dsimp [a] at hai; linarith only [hai]
    have hid : t * (t + q ^ 2 / t) = t ^ 2 + q ^ 2 := by field_simp [ht_pos.ne']
    have htuv : t * (u i + v i) = t ^ 2 + q ^ 2 := by rw [hsum, hid]
    have hδ0 : δ i = -(t - u i) * (t - v i) := by
      dsimp [δ]
      linarith only [htuv, show t * (u i + v i) = t ^ 2 + u i * v i - (t - u i) * (t - v i) by ring]
    linarith only [hmul, hδ0, hδ_nn i]
  let S : Fin 3 → ℝ := fun i => u i + v i
  have hS_eq : ∀ i : Fin 3, S i = a i + 2 / 3 := fun i => by dsimp [S, a]; ring
  let r : Fin 3 → ℝ := fun i => Real.sqrt (S i ^ 2 - 4 * q ^ 2)
  have hr_sq : ∀ i : Fin 3, r i ^ 2 = S i ^ 2 - 4 * q ^ 2 := fun i => by
    apply Real.sq_sqrt
    have := hS_ge i
    nlinarith only [this, hq_pos]
  by_cases hzero : ∃ i : Fin 3, r i = 0
  · rcases hzero with ⟨i, hri0⟩
    have hSi : S i = 2 * q := by
      have := hr_sq i; rw [hri0, zero_pow (by norm_num)] at this
      nlinarith only [this, hS_ge i, hq_pos]
    have hai : a i = 2 * q - 2 / 3 := by linarith only [hS_eq i, hSi]
    have hqJ : q ≤ jointQ := by
      by_contra hnJ
      have h12 : 12 * a i ^ 2 ≤ blockBound q := by linarith only [ha_sq_bound i, hR_le]
      simp only [blockBound, hnJ, ↓reduceIte, boundZ] at h12
      have hai_sq : a i ^ 2 ≤ (1 / 3 - 3 * q ^ 2) ^ 2 := by linarith only [h12]
      rw [hai] at hai_sq
      have hcomp : (1 / 3 - 3 * q ^ 2) < 2 / 3 - 2 * q := by
        have : (2 / 3 - 2 * q) - (1 / 3 - 3 * q ^ 2) = 3 * (q - 1 / 3) ^ 2 := by ring
        nlinarith only [this, hq_hi]
      have hposZ : 0 < 1 / 3 - 3 * q ^ 2 := by nlinarith only [hq_pos, hq_hi]
      nlinarith only [hai_sq, hcomp, hposZ]
    have hdiff0 : (7 * q ^ 2 + 2 * q - 1) ^ 2 / (3 * (1 + q) ^ 2 * (1 + 2 * q)) ≤ 0 := by
      rw [← diff23_D_eq q hq1_ne hq2_ne]
      have hbdD : 8 * R2 = boundD q := by simpa [blockBound, hqJ] using hR2_eq
      have h12 : 12 * a i ^ 2 ≤ boundD q := by linarith only [ha_sq_bound i, hbdD]
      rw [hai] at h12
      linarith only [h12, show (2 * q - 2 / 3) ^ 2 = (2 / 3 - 2 * q) ^ 2 by ring]
    have hpoly0 : 7 * q ^ 2 + 2 * q - 1 = 0 := by
      have hpos_den : 0 < 3 * (1 + q) ^ 2 * (1 + 2 * q) := by positivity
      have hsq_le : (7 * q ^ 2 + 2 * q - 1) ^ 2 ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hdiff0 hpos_den.le
        rwa [div_mul_cancel₀ _ hpos_den.ne', zero_mul] at this
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    have hq_sqMin : q = sqMin := eq_sqMin_of_poly_zero hq_lo hpoly0
    have h6A_eq_R2 : 6 * A ^ 2 = R2 := by
      have h := six_A_D_eq q hq1_ne hq2_ne
      simp only [A, hqJ, ↓reduceIte]
      rw [hpoly0, mul_zero, zero_div] at h
      have hbdD : 8 * R2 = boundD q := by simpa [blockBound, hqJ] using hR2_eq
      linarith only [h, hbdD]
    have hother : ∀ j : Fin 3, j ≠ i → δ j = 0 := by
      intro j hji
      obtain ⟨k, hki, hkj, hsum_k, hR2_k⟩ := fin3_ne_pair a i j hji
      have hsum_ijk : a i + a j + a k = 0 := by linarith only [hsum_k, ha_sum]
      have hR2_ijk : R2 = a i ^ 2 + a j ^ 2 + a k ^ 2 := by linarith only [hR2_k, hR2_def]
      have h3ai : 3 * a i ^ 2 = 2 * R2 := by
        have h12 : (2 / 3 - 2 * q) ^ 2 = boundD q / 12 := by
          have := diff23_D_eq q hq1_ne hq2_ne
          rw [hpoly0, zero_pow (by norm_num), zero_div] at this
          linarith only [this]
        have hbdD : boundD q = 8 * R2 := by simpa [blockBound, hqJ] using hR2_eq.symm
        rw [hai, show (2 * q - 2 / 3) ^ 2 = (2 / 3 - 2 * q) ^ 2 by ring, h12, hbdD]
        ring
      have hjk_eq : a j = a k := by
        have hdiff_sq : (a j - a k) ^ 2 = 2 * R2 - 3 * a i ^ 2 := by
          have ha_eq : a i = -(a j + a k) := by linarith only [hsum_ijk]
          rw [hR2_ijk, ha_eq]
          ring
        rw [h3ai, sub_self] at hdiff_sq
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
      have haj_eq_A : a j = A := by
        have haj_nn : 0 < a j := by linarith only [hsum_ijk, hjk_eq, hai, hq_hi]
        have hR_6 : R2 = 6 * a j ^ 2 := by
          have ha_eq : a i = -2 * a j := by linarith only [hsum_ijk, hjk_eq]
          rw [hR2_ijk, ha_eq, ← hjk_eq]
          ring
        have hsq_eq : a j ^ 2 = A ^ 2 := by linarith only [hR_6, h6A_eq_R2]
        nlinarith only [hsq_eq, haj_nn, hA_pos]
      exact hδ_zero_of_A hqJ j haj_eq_A
    have hi_zero : δ i = 0 := by
      have ⟨j, k, hij, hjk, hki⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i := by
        fin_cases i
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      have hdj := hother j hij.symm
      have hdk := hother k hki
      linarith only [hδ_nn i, hδ_tri i j k hij hjk hki, hdj, hdk]
    intro m
    by_cases hm : m = i
    · rw [hm]; exact (sub_eq_zero.mp hi_zero).symm
    · exact (sub_eq_zero.mp (hother m hm)).symm
  · push Not at hzero
    have hr_pos : ∀ i : Fin 3, 0 < r i := fun i =>
      lt_of_le_of_ne (Real.sqrt_nonneg _) (hzero i).symm
    have hm353_a : 3 * (4 * q ^ 2 - 4 / 9) ^ 2 - (8 / 3 + 8 * q ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) -
        16 * (a 0 * a 1 * a 2) = 0 := by rw [← hR2_def]; exact hm353_eq
    exact m354_case_pos u v q hu_sum hv_sum hδ_nn hδ_tri hm353_a hr_pos hr_sq

end Sphere.Proofs
