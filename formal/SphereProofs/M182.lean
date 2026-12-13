import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M182Work

private lemma angleAt_comm {n : ℕ} (X : Points n) (t : ℝ) (a b : Fin n) :
    angleAt X t a b = angleAt X t b a := by
  simp only [angleAt, real_inner_comm]

private lemma angleAt_contact {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (hc : contact X t a b) (ht0 : 0 < t) (ht1 : t < 1) :
    angleAt X t a b = alpha t := by
  dsimp only [angleAt, alpha]
  rw [hc.2]
  have hs2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + t ≠ 0 := by linarith
  have hratio : (t - t ^ 2) / (1 - t ^ 2) = t / (1 + t) := by
    field_simp [hs2, h2]
    ring
  rw [hratio]

private lemma fin4_sum_of_ne {f : Fin 4 → ℝ} {k₀ k₁ k₂ k₃ : Fin 4}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h03 : k₀ ≠ k₃)
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    ∑ k : Fin 4, f k = f k₀ + f k₁ + f k₂ + f k₃ := by
  have hcover : ∀ x : Fin 4, x = k₀ ∨ x = k₁ ∨ x = k₂ ∨ x = k₃ := by
    intro x
    by_contra hx
    simp only [not_or] at hx
    have hcard : ({x, k₀, k₁, k₂, k₃} : Finset (Fin 4)).card = 5 := by
      simp [Finset.card_insert_of_notMem, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2,
        h01, h02, h03, h12, h13, h23]
    have hle : ({x, k₀, k₁, k₂, k₃} : Finset (Fin 4)).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    omega
  have hpt : ∀ i : Fin 4,
      f i = (if i = k₀ then f k₀ else 0) + (if i = k₁ then f k₁ else 0) +
        (if i = k₂ then f k₂ else 0) + (if i = k₃ then f k₃ else 0) := by
    intro i
    rcases hcover i with rfl | rfl | rfl | rfl <;>
      simp [h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have hsingle : ∀ k : Fin 4, (∑ i : Fin 4, if i = k then f k else 0) = f k := by
    intro k
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp
  calc
    ∑ i : Fin 4, f i = ∑ i : Fin 4, ((if i = k₀ then f k₀ else 0) + (if i = k₁ then f k₁ else 0) +
        (if i = k₂ then f k₂ else 0) + (if i = k₃ then f k₃ else 0)) := by
      congr 1; funext i; exact hpt i
    _ = (∑ i : Fin 4, if i = k₀ then f k₀ else 0) + (∑ i : Fin 4, if i = k₁ then f k₁ else 0) +
        (∑ i : Fin 4, if i = k₂ then f k₂ else 0) + (∑ i : Fin 4, if i = k₃ then f k₃ else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = f k₀ + f k₁ + f k₂ + f k₃ := by
      rw [hsingle k₀, hsingle k₁, hsingle k₂, hsingle k₃]

private lemma fan_deg3_sum_aux {n : ℕ} {X : Points n} {t : ℝ} {v a b c : Fin n}
    (u : Fin 3 → Fin n) (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, contact X t v i ↔ ∃ k, u k = i)
    (hsum : ∑ k : Fin 3, angleAt X t (u k) (u (k + 1)) = 2 * Real.pi)
    (hN : ∀ z, contact X t v z ↔ z = a ∨ z = b ∨ z = c) :
    angleAt X t a b + angleAt X t b c + angleAt X t c a = 2 * Real.pi := by
  have hu0 : u 0 = a ∨ u 0 = b ∨ u 0 = c := (hN (u 0)).mp ((hu_mem (u 0)).mpr ⟨0, rfl⟩)
  have hu1 : u 1 = a ∨ u 1 = b ∨ u 1 = c := (hN (u 1)).mp ((hu_mem (u 1)).mpr ⟨1, rfl⟩)
  have hu2 : u 2 = a ∨ u 2 = b ∨ u 2 = c := (hN (u 2)).mp ((hu_mem (u 2)).mpr ⟨2, rfl⟩)
  have h01 : u 0 ≠ u 1 := hu_inj.ne (by decide)
  have h02 : u 0 ≠ u 2 := hu_inj.ne (by decide)
  have h12 : u 1 ≠ u 2 := hu_inj.ne (by decide)
  rw [Fin.sum_univ_three] at hsum
  change angleAt X t (u 0) (u 1) + angleAt X t (u 1) (u 2) + angleAt X t (u 2) (u 0) =
    2 * Real.pi at hsum
  rcases hu0 with h0 | h0 | h0 <;> rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 hsum
  all_goals first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | exact hsum
    | (rw [← hsum, angleAt_comm X t a c, angleAt_comm X t c b, angleAt_comm X t b a]; ring)
    | (rw [← hsum]; ring)

private lemma fan_deg3_sum {n : ℕ} {X : Points n} {t : ℝ} {v a b c : Fin n}
    (hFan : Fan X t v)
    (hN : ∀ z, contact X t v z ↔ z = a ∨ z = b ∨ z = c) :
    angleAt X t a b + angleAt X t b c + angleAt X t c a = 2 * Real.pi := by
  rcases hFan with ⟨d, _hd, u, hd34, hu_inj, hu_mem, _, hsum, _⟩
  rcases hd34 with rfl | rfl
  · exact fan_deg3_sum_aux u hu_inj hu_mem hsum hN
  · exfalso
    have hsub : Finset.univ.image u ⊆ ({a, b, c} : Finset (Fin n)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      have hk := (hN (u k)).mp ((hu_mem (u k)).mpr ⟨k, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hk
    have hcard_img : (Finset.univ.image u).card = 4 := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_set : ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
      linarith [Finset.card_insert_le a {b, c}, Finset.card_insert_le b {c},
        Finset.card_singleton c]
    have hle := Finset.card_le_card hsub
    omega

private lemma fan_deg4_cycle {n : ℕ} {X : Points n} {t : ℝ} {v a b c e : Fin n}
    (hFan : Fan X t v)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (h1 : NextRay X t a v b ∨ NextRay X t b v a)
    (h2 : NextRay X t b v c ∨ NextRay X t c v b)
    (h3 : NextRay X t c v e ∨ NextRay X t e v c)
    (h4 : NextRay X t e v a ∨ NextRay X t a v e) :
    angleAt X t a b + angleAt X t b c + angleAt X t c e + angleAt X t e a = 2 * Real.pi := by
  rcases hFan with ⟨d, _hd, u, hd34, _, hu_mem, hu_next, hsum, _⟩
  rcases hd34 with rfl | rfl
  · exfalso
    obtain ⟨ka, hka⟩ := (hu_mem a).mp (by rcases h1 with h | h; exact h.1; exact h.2.1)
    obtain ⟨kb, hkb⟩ := (hu_mem b).mp (by rcases h1 with h | h; exact h.2.1; exact h.1)
    obtain ⟨kc, hkc⟩ := (hu_mem c).mp (by rcases h2 with h | h; exact h.2.1; exact h.1)
    obtain ⟨ke, hke⟩ := (hu_mem e).mp (by rcases h3 with h | h; exact h.2.1; exact h.1)
    have hka_kb : ka ≠ kb := fun h => hab (by rw [← hka, ← hkb, h])
    have hka_kc : ka ≠ kc := fun h => hac (by rw [← hka, ← hkc, h])
    have hka_ke : ka ≠ ke := fun h => hae (by rw [← hka, ← hke, h])
    have hkb_kc : kb ≠ kc := fun h => hbc (by rw [← hkb, ← hkc, h])
    have hkb_ke : kb ≠ ke := fun h => hbe (by rw [← hkb, ← hke, h])
    have hkc_ke : kc ≠ ke := fun h => hce (by rw [← hkc, ← hke, h])
    have hcard : ({ka, kb, kc, ke} : Finset (Fin 3)).card = 4 := by
      simp [Finset.card_insert_of_notMem, hka_kb, hka_kc, hka_ke, hkb_kc, hkb_ke, hkc_ke]
    have hle : ({ka, kb, kc, ke} : Finset (Fin 3)).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    omega
  · have pick : ∀ x y : Fin n, NextRay X t x v y ∨ NextRay X t y v x →
        ∃ k : Fin 4, (u k = x ∧ u (k + 1) = y) ∨ (u k = y ∧ u (k + 1) = x) := by
      intro x y hxy
      rcases hxy with h | h
      · rcases (hu_next x y).mp h with ⟨k, hk1, hk2⟩
        exact ⟨k, Or.inl ⟨hk1, hk2⟩⟩
      · rcases (hu_next y x).mp h with ⟨k, hk1, hk2⟩
        exact ⟨k, Or.inr ⟨hk1, hk2⟩⟩
    obtain ⟨k0, hk0⟩ := pick a b h1
    obtain ⟨k1, hk1⟩ := pick b c h2
    obtain ⟨k2, hk2⟩ := pick c e h3
    obtain ⟨k3, hk3⟩ := pick e a h4
    have h01 : k0 ≠ k1 := by
      intro h; rw [h] at hk0
      rcases hk0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hk1 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    have h02 : k0 ≠ k2 := by
      intro h; rw [h] at hk0
      rcases hk0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hk2 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    have h03 : k0 ≠ k3 := by
      intro h; rw [h] at hk0
      rcases hk0 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hk3 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    have h12 : k1 ≠ k2 := by
      intro h; rw [h] at hk1
      rcases hk1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hk2 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    have h13 : k1 ≠ k3 := by
      intro h; rw [h] at hk1
      rcases hk1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hk3 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    have h23 : k2 ≠ k3 := by
      intro h; rw [h] at hk2
      rcases hk2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hk3 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    rw [fin4_sum_of_ne h01 h02 h03 h12 h13 h23] at hsum
    have gval : ∀ (k : Fin 4) (x y : Fin n),
        ((u k = x ∧ u (k + 1) = y) ∨ (u k = y ∧ u (k + 1) = x)) →
        angleAt X t (u k) (u (k + 1)) = angleAt X t x y := by
      intro k x y h
      rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB]
      · rw [hA, hB, angleAt_comm]
    rw [gval k0 a b hk0, gval k1 b c hk1, gval k2 c e hk2, gval k3 e a hk3] at hsum
    exact hsum

private lemma cos_pi_div_two_sub_aux (θ : ℝ) : Real.cos (Real.pi / 2 - θ) = Real.sin θ := by
  rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma sin_pi_div_two_sub_aux (θ : ℝ) : Real.sin (Real.pi / 2 - θ) = Real.cos θ := by
  rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma halfCot_pi_sub_half (θ : ℝ) :
    halfCot (Real.pi - θ / 2) = Real.sin (θ / 4) / Real.cos (θ / 4) := by
  dsimp only [halfCot]
  rw [show (Real.pi - θ / 2) / 2 = Real.pi / 2 - θ / 4 by ring,
    cos_pi_div_two_sub_aux, sin_pi_div_two_sub_aux]

private lemma pPoly_strictAnti (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 131 / 500)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 131 / 500) (hxy : x < y) :
    3 * y ^ 3 - 9 * y ^ 2 - 3 * y + 1 < 3 * x ^ 3 - 9 * x ^ 2 - 3 * x + 1 := by
  have hfac :
      (3 * x ^ 3 - 9 * x ^ 2 - 3 * x + 1) - (3 * y ^ 3 - 9 * y ^ 2 - 3 * y + 1) =
      (y - x) * (3 + 9 * (x + y) - 3 * (x ^ 2 + x * y + y ^ 2)) := by
    ring
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < 3 + 9 * (x + y) - 3 * (x ^ 2 + x * y + y ^ 2) := by
    nlinarith
  have hdiff := mul_pos h1 h2
  linarith [hfac, hdiff]

private lemma m182_alg_contradiction {t α u v c s : ℝ}
    (ht0 : 0 < t) (ht_small : t < 131 / 500)
    (ha_low : 2 * Real.pi / 5 < α) (ha_high : α < Real.pi / 2)
    (hcos_a : Real.cos α = t / (1 + t))
    (hc_def : c = Real.cos (u - v)) (hs_def : s = Real.sin (α / 2))
    (hu_low : α / 4 < u) (hv_low : α / 4 < v) (huv_sum : u + v = Real.pi / 2 - α / 2)
    (hcs_eq : c * (1 - t) = s * (1 + t))
    (hbranch : (isCodeRoot codeM ∧ t ≤ codeM) ∨ 57 / 250 < t) : False := by
  have ha2_pos : 0 < α / 2 := by linarith [Real.pi_pos]
  have ha2_lt : α / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hs_pos : 0 < s := by
    rw [hs_def]
    exact Real.sin_pos_of_pos_of_lt_pi ha2_pos (by linarith [Real.pi_pos])
  have hc0_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha2_lt⟩
  have hcos_a2 : Real.cos α = 1 - 2 * s ^ 2 := by
    rw [show α = α / 2 + α / 2 by ring, Real.cos_add, hs_def]
    have hsq := Real.cos_sq_add_sin_sq (α / 2)
    linarith [show Real.cos (α / 2) * Real.cos (α / 2) - Real.sin (α / 2) * Real.sin (α / 2) =
      Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 by ring]
  have hs_sq : 2 * s ^ 2 * (1 + t) = 1 := by
    have h1 : 1 - 2 * s ^ 2 = t / (1 + t) := by rw [← hcos_a2, hcos_a]
    have hpos : 1 + t ≠ 0 := by linarith
    have hmul := congrArg (fun z => z * (1 + t)) h1
    rw [div_mul_cancel₀ _ hpos] at hmul
    linarith
  rcases hbranch with ⟨hm, htm⟩ | ht57
  · have hdiff_lt : u - v < Real.pi / 2 - α ∧ v - u < Real.pi / 2 - α := by
      constructor <;> linarith
    have hsin_lt_c : Real.sin α < c := by
      have hp_pos : 0 < Real.pi / 2 - α := by linarith
      have hp_lt : Real.pi / 2 - α < Real.pi := by linarith [Real.pi_pos]
      have hsub_cos : ∀ δ : ℝ, 0 ≤ δ → δ < Real.pi / 2 - α →
          Real.sin α < Real.cos δ := by
        intro δ hδ0 hδ1
        rw [← cos_pi_div_two_sub_aux α]
        exact Real.strictAntiOn_cos ⟨hδ0, by linarith⟩ ⟨hp_pos.le, hp_lt.le⟩ hδ1
      rw [hc_def]
      rcases le_or_gt v u with huv | hvu
      · exact hsub_cos (u - v) (sub_nonneg.mpr huv) hdiff_lt.1
      · have hce : Real.cos (u - v) = Real.cos (v - u) := by
          rw [← Real.cos_neg]; ring_nf
        rw [hce]
        exact hsub_cos (v - u) (sub_nonneg.mpr hvu.le) hdiff_lt.2
    have hsin_a : Real.sin α = 2 * s * Real.cos (α / 2) := by
      rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul, hs_def]
      ring
    have h1t_pos : 0 < 1 - t := by linarith
    have hmul_c : 2 * s * Real.cos (α / 2) * (1 - t) < s * (1 + t) := by
      rw [← hsin_a, ← hcs_eq]
      exact mul_lt_mul_of_pos_right hsin_lt_c h1t_pos
    have hdiv_s : 2 * Real.cos (α / 2) * (1 - t) < 1 + t := by
      by_contra hle
      rw [not_lt] at hle
      have hbad : s * (1 + t) ≤ s * (2 * Real.cos (α / 2) * (1 - t)) :=
        mul_le_mul_of_nonneg_left hle hs_pos.le
      linarith
    have hsq_pos : (2 * Real.cos (α / 2) * (1 - t)) ^ 2 < (1 + t) ^ 2 :=
      pow_lt_pow_left₀ hdiv_s (mul_nonneg (mul_nonneg zero_le_two hc0_pos.le) h1t_pos.le) two_ne_zero
    have hc0_sq : 2 * Real.cos (α / 2) ^ 2 * (1 + t) = 1 + 2 * t := by
      have hcs := Real.cos_sq_add_sin_sq (α / 2)
      rw [← hs_def] at hcs
      have hmul : 2 * (1 + t) * (Real.cos (α / 2) ^ 2 + s ^ 2) = 2 * (1 + t) * 1 := by rw [hcs]
      linarith [hmul, hs_sq, show 2 * (1 + t) * (Real.cos (α / 2) ^ 2 + s ^ 2) =
        2 * Real.cos (α / 2) ^ 2 * (1 + t) + 2 * s ^ 2 * (1 + t) by ring]
    have hpow : 4 * Real.cos (α / 2) ^ 2 * (1 - t) ^ 2 < (1 + t) ^ 2 := by
      linarith [show (2 * Real.cos (α / 2) * (1 - t)) ^ 2 =
        4 * Real.cos (α / 2) ^ 2 * (1 - t) ^ 2 by ring]
    have hmul_1t : 4 * Real.cos (α / 2) ^ 2 * (1 + t) * (1 - t) ^ 2 < (1 + t) ^ 3 := by
      have h1pt : 0 < 1 + t := by linarith
      calc
        4 * Real.cos (α / 2) ^ 2 * (1 + t) * (1 - t) ^ 2
            = (4 * Real.cos (α / 2) ^ 2 * (1 - t) ^ 2) * (1 + t) := by ring
        _ < (1 + t) ^ 2 * (1 + t) := mul_lt_mul_of_pos_right hpow h1pt
        _ = (1 + t) ^ 3 := by ring
    have hpoly_lt : 3 * t ^ 3 - 9 * t ^ 2 - 3 * t + 1 < 0 := by
      have hid : 4 * Real.cos (α / 2) ^ 2 * (1 + t) * (1 - t) ^ 2 =
          2 * (1 + 2 * t) * (1 - t) ^ 2 := by
        calc
          4 * Real.cos (α / 2) ^ 2 * (1 + t) * (1 - t) ^ 2
              = 2 * (2 * Real.cos (α / 2) ^ 2 * (1 + t)) * (1 - t) ^ 2 := by ring
          _ = 2 * (1 + 2 * t) * (1 - t) ^ 2 := by rw [hc0_sq]
      rw [hid] at hmul_1t
      linarith
    have hpoly_nonneg : 0 ≤ 3 * t ^ 3 - 9 * t ^ 2 - 3 * t + 1 := by
      rcases eq_or_lt_of_le htm with rfl | hlt
      · exact hm.2.2.symm.le
      · have hanti := pPoly_strictAnti t codeM ht0.le ht_small.le (by linarith [hm.1])
          (by linarith [hm.2.1]) hlt
        linarith [hm.2.2]
    linarith
  · have hc_le : c ≤ 1 := by rw [hc_def]; exact Real.cos_le_one (u - v)
    have h1t_pos : 0 < 1 - t := by linarith
    have hs_le : s * (1 + t) ≤ 1 - t := by
      rw [← hcs_eq]
      exact mul_le_of_le_one_left h1t_pos.le hc_le
    have hpow := pow_le_pow_left₀ (mul_nonneg hs_pos.le (by linarith)) hs_le 2
    have hs_sq_le : s ^ 2 * (1 + t) ^ 2 ≤ (1 - t) ^ 2 := by
      calc
        s ^ 2 * (1 + t) ^ 2 = (s * (1 + t)) ^ 2 := by ring
        _ ≤ (1 - t) ^ 2 := hpow
    have hquad_ge : 1 + t ≤ 2 * (1 - t) ^ 2 := by
      have : s ^ 2 * (1 + t) ^ 2 = (1 + t) / 2 := by
        calc
          s ^ 2 * (1 + t) ^ 2 = (2 * s ^ 2 * (1 + t)) * ((1 + t) / 2) := by ring
          _ = 1 * ((1 + t) / 2) := by rw [hs_sq]
          _ = (1 + t) / 2 := one_mul _
      linarith
    have hneg : 0 < (t - 57 / 250) * (5 / 2 - (t + 57 / 250)) :=
      mul_pos (by linarith) (by linarith)
    linarith

end M182Work
open M182Work

theorem verifiedM182 (hM170 : M170) : M182 := by
  intro n X t hSt hLim hLoc hReal
  have ht0 : 0 < t := hSt.pos
  have htq : t ≤ codeQ := hSt.upper
  have hF : AngleFacts t := hM170 t ht0 htq
  have ht_small : t < 131 / 500 := hF.small
  have ht1 : t < 1 := lt_trans ht_small (by norm_num)
  rcases hReal with ⟨hlen7, p, hp⟩
  change 7 ≤ n at hlen7
  let q : Fin 7 → Fin n := fun k => p ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlen7⟩
  have hq_ne : ∀ {i j : Fin 7}, i ≠ j → q i ≠ q j := by
    intro i j hij h
    apply hij
    exact Fin.ext (by have := congrArg Fin.val (p.injective h); simpa [q] using this)
  have hcon : ∀ i j : Fin 7,
      j.val ∈ ((rows .g7B)[i.val]?.getD []) → contact X t (q i) (q j) := by
    intro i j hmem
    exact (hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen7⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen7⟩).mpr hmem
  have hncon : ∀ i j : Fin 7,
      j.val ∉ ((rows .g7B)[i.val]?.getD []) → ¬ contact X t (q i) (q j) := by
    intro i j hnmem hc
    exact hnmem ((hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen7⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen7⟩).mp hc)
  have hN_of : ∀ i a b c : Fin 7,
      ((rows .g7B)[i.val]?.getD []) = [a.val, b.val, c.val] →
      ∀ z : Fin n, contact X t (q i) z ↔ z = q a ∨ z = q b ∨ z = q c := by
    intro i a b c hrow z
    have hz := hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen7⟩ (p.symm z)
    rw [Equiv.apply_symm_apply, hrow] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    constructor
    · intro hcz
      rcases hz.mp hcz with h | h | h
      · left; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p (Fin.ext h))
      · right; left; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p (Fin.ext h))
      · right; right; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p (Fin.ext h))
    · intro hzq
      apply hz.mpr
      rcases hzq with rfl | rfl | rfl
      · left; simp [q]
      · right; left; simp [q]
      · right; right; simp [q]
  have e01 : contact X t (q 0) (q 1) := hcon 0 1 (by decide)
  have e02 : contact X t (q 0) (q 2) := hcon 0 2 (by decide)
  have e03 : contact X t (q 0) (q 3) := hcon 0 3 (by decide)
  have e04 : contact X t (q 0) (q 4) := hcon 0 4 (by decide)
  have e10 : contact X t (q 1) (q 0) := hcon 1 0 (by decide)
  have e12 : contact X t (q 1) (q 2) := hcon 1 2 (by decide)
  have e15 : contact X t (q 1) (q 5) := hcon 1 5 (by decide)
  have e20 : contact X t (q 2) (q 0) := hcon 2 0 (by decide)
  have e21 : contact X t (q 2) (q 1) := hcon 2 1 (by decide)
  have e26 : contact X t (q 2) (q 6) := hcon 2 6 (by decide)
  have e30 : contact X t (q 3) (q 0) := hcon 3 0 (by decide)
  have e34 : contact X t (q 3) (q 4) := hcon 3 4 (by decide)
  have e35 : contact X t (q 3) (q 5) := hcon 3 5 (by decide)
  have e40 : contact X t (q 4) (q 0) := hcon 4 0 (by decide)
  have e43 : contact X t (q 4) (q 3) := hcon 4 3 (by decide)
  have e46 : contact X t (q 4) (q 6) := hcon 4 6 (by decide)
  have e51 : contact X t (q 5) (q 1) := hcon 5 1 (by decide)
  have e53 : contact X t (q 5) (q 3) := hcon 5 3 (by decide)
  have e56 : contact X t (q 5) (q 6) := hcon 5 6 (by decide)
  have e62 : contact X t (q 6) (q 2) := hcon 6 2 (by decide)
  have e64 : contact X t (q 6) (q 4) := hcon 6 4 (by decide)
  have e65 : contact X t (q 6) (q 5) := hcon 6 5 (by decide)
  have sq1530 : SquareContact X t (q 1) (q 5) (q 3) (q 0) :=
    ⟨hq_ne (by decide), hq_ne (by decide), e15, e53, e30, e01,
      hncon 1 3 (by decide), hncon 5 0 (by decide)⟩
  have sq2640 : SquareContact X t (q 2) (q 6) (q 4) (q 0) :=
    ⟨hq_ne (by decide), hq_ne (by decide), e26, e64, e40, e02,
      hncon 2 4 (by decide), hncon 6 0 (by decide)⟩
  have sq1265 : SquareContact X t (q 1) (q 2) (q 6) (q 5) :=
    ⟨hq_ne (by decide), hq_ne (by decide), e12, e26, e65, e51,
      hncon 1 6 (by decide), hncon 2 5 (by decide)⟩
  have hf0 : angleAt X t (q 1) (q 2) + angleAt X t (q 2) (q 4) +
      angleAt X t (q 4) (q 3) + angleAt X t (q 3) (q 1) = 2 * Real.pi := by
    refine fan_deg4_cycle (hLoc.fans (q 0) ⟨q 1, e01⟩) (hq_ne (by decide)) (hq_ne (by decide))
      (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide))
      ?_ ?_ ?_ ?_
    · exact hLoc.short (q 1) (q 0) (q 2) (hq_ne (by decide)) e01 e02 (Or.inl e12)
    · exact hLoc.short (q 2) (q 0) (q 4) (hq_ne (by decide)) e02 e04
        (Or.inr ⟨q 6, ⟨hq_ne (by decide), hq_ne (by decide), e20, e04, e46, e62,
          hncon 2 4 (by decide), hncon 0 6 (by decide)⟩⟩)
    · exact hLoc.short (q 4) (q 0) (q 3) (hq_ne (by decide)) e04 e03 (Or.inl e43)
    · exact hLoc.short (q 3) (q 0) (q 1) (hq_ne (by decide)) e03 e01
        (Or.inr ⟨q 5, ⟨hq_ne (by decide), hq_ne (by decide), e30, e01, e15, e53,
          hncon 3 1 (by decide), hncon 0 5 (by decide)⟩⟩)
  rw [angleAt_contact e12 ht0 ht1, angleAt_contact e43 ht0 ht1, angleAt_comm X t (q 3) (q 1)] at hf0
  set x := angleAt X t (q 1) (q 3)
  set y := angleAt X t (q 2) (q 4)
  have hxy_sum : x + y = 2 * Real.pi - 2 * alpha t := by linarith
  have hSq1 := hLoc.squares (q 1) (q 5) (q 3) (q 0) sq1530
  have hSq2 := hLoc.squares (q 2) (q 6) (q 4) (q 0) sq2640
  have hx_range : alpha t < x ∧ x < 2 * alpha t := ⟨hSq1.1, hSq1.2.1⟩
  have hy_range : alpha t < y ∧ y < 2 * alpha t := ⟨hSq2.1, hSq2.2.1⟩
  have hf1 := fan_deg3_sum (hLoc.fans (q 1) ⟨q 0, e10⟩) (hN_of 1 0 2 5 rfl)
  have hf2 := fan_deg3_sum (hLoc.fans (q 2) ⟨q 0, e20⟩) (hN_of 2 0 1 6 rfl)
  have hf3 := fan_deg3_sum (hLoc.fans (q 3) ⟨q 0, e30⟩) (hN_of 3 0 4 5 rfl)
  have hf4 := fan_deg3_sum (hLoc.fans (q 4) ⟨q 0, e40⟩) (hN_of 4 0 3 6 rfl)
  have hf5 := fan_deg3_sum (hLoc.fans (q 5) ⟨q 1, e51⟩) (hN_of 5 1 3 6 rfl)
  have hf6 := fan_deg3_sum (hLoc.fans (q 6) ⟨q 2, e62⟩) (hN_of 6 2 4 5 rfl)
  rw [angleAt_contact e02 ht0 ht1, angleAt_comm X t (q 5) (q 0)] at hf1
  rw [angleAt_contact e01 ht0 ht1, angleAt_comm X t (q 6) (q 0)] at hf2
  rw [angleAt_contact e04 ht0 ht1, angleAt_comm X t (q 5) (q 0)] at hf3
  rw [angleAt_contact e03 ht0 ht1, angleAt_comm X t (q 6) (q 0)] at hf4
  rw [angleAt_comm X t (q 6) (q 1)] at hf5
  rw [angleAt_comm X t (q 5) (q 2)] at hf6
  have h25_45 : angleAt X t (q 4) (q 5) = angleAt X t (q 2) (q 5) := by linarith [hf1, hf3]
  have h16_36 : angleAt X t (q 3) (q 6) = angleAt X t (q 1) (q 6) := by linarith [hf2, hf4]
  set C1 := angleAt X t (q 1) (q 6)
  set C0 := angleAt X t (q 2) (q 5)
  have hC1_eq : C1 = Real.pi - x / 2 := by linarith [hf5, h16_36]
  have hC0_eq : C0 = Real.pi - y / 2 := by linarith [hf6, h25_45]
  have hSq3 := hLoc.squares (q 1) (q 2) (q 6) (q 5) sq1265
  have hC0_adj : adjacentAngle t C1 = C0 := hSq3.2.2.symm
  have hC1_Ioo : C1 ∈ Set.Ioo 0 Real.pi := by
    rw [hC1_eq]
    constructor <;> linarith [hx_range.1, hx_range.2, hF.range.1, hF.range.2]
  have hC0_Ioo : C0 ∈ Set.Ioo 0 Real.pi := by
    rw [hC0_eq]
    constructor <;> linarith [hy_range.1, hy_range.2, hF.range.1, hF.range.2]
  have hhalf : halfCot C1 * halfCot C0 = t := (hF.half C1 C0 hC1_Ioo hC0_Ioo).mpr hC0_adj
  rw [hC1_eq, hC0_eq, halfCot_pi_sub_half, halfCot_pi_sub_half] at hhalf
  set u := x / 4
  set v := y / 4
  set c := Real.cos (u - v)
  set s := Real.sin (alpha t / 2)
  have hu_pos : 0 < u := by dsimp [u]; linarith [hx_range.1, hF.range.1]
  have hu_lt : u < Real.pi / 2 := by dsimp [u]; linarith [hx_range.2, hF.range.2]
  have hv_pos : 0 < v := by dsimp [v]; linarith [hy_range.1, hF.range.1]
  have hv_lt : v < Real.pi / 2 := by dsimp [v]; linarith [hy_range.2, hF.range.2]
  have hcu_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hu_lt⟩
  have hcv_pos : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv_lt⟩
  have huv_sum : u + v = Real.pi / 2 - alpha t / 2 := by dsimp [u, v]; linarith
  have hcos_sum : Real.cos (u + v) = s := by
    rw [huv_sum, cos_pi_div_two_sub_aux]
  have h2ss : 2 * (Real.sin u * Real.sin v) = c - s := by
    rw [← hcos_sum]
    dsimp [c]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have h2cc : 2 * (Real.cos u * Real.cos v) = c + s := by
    rw [← hcos_sum]
    dsimp [c]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hcs_pos : 0 < c + s := by
    rw [← h2cc]
    positivity
  have ht_frac : t = (c - s) / (c + s) := by
    rw [← hhalf]
    have hcprod : Real.cos u * Real.cos v ≠ 0 := (mul_pos hcu_pos hcv_pos).ne'
    calc
      (Real.sin u / Real.cos u) * (Real.sin v / Real.cos v)
          = (2 * (Real.sin u * Real.sin v)) / (2 * (Real.cos u * Real.cos v)) := by
        field_simp [hcprod]
      _ = (c - s) / (c + s) := by rw [h2ss, h2cc]
  have hcs_eq : c * (1 - t) = s * (1 + t) := by
    have hmul := congrArg (fun z => z * (c + s)) ht_frac
    rw [div_mul_cancel₀ _ hcs_pos.ne'] at hmul
    linarith
  have hbranch : (isCodeRoot codeM ∧ t ≤ codeM) ∨ 57 / 250 < t := by
    rcases hLim with ⟨_, hm, htm⟩ | ⟨_, ht57⟩
    · exact Or.inl ⟨hm, htm⟩
    · exact Or.inr ht57
  exact m182_alg_contradiction ht0 ht_small hF.range.1 hF.range.2 hF.cosine rfl rfl
    (by dsimp [u]; linarith [hx_range.1]) (by dsimp [v]; linarith [hy_range.1]) huv_sum
    hcs_eq hbranch

end Sphere.Proofs
