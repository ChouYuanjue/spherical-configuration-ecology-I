import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M181Work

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

private lemma cos_three_mul_aux (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  have h1 : 3 * θ = 2 * θ + θ := by ring
  have h2 : 2 * θ = θ + θ := by ring
  rw [h1, Real.cos_add, h2, Real.cos_add, Real.sin_add]
  have hs := Real.cos_sq_add_sin_sq θ
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  calc
    (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ) * Real.cos θ -
        (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ) * Real.sin θ
        = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by ring
    _ = Real.cos θ ^ 3 - 3 * Real.cos θ * (1 - Real.cos θ ^ 2) := by rw [hsin2]
    _ = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by ring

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

private lemma pPoly_injOn {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 131 / 500)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 131 / 500)
    (hx_root : 3 * x ^ 3 - 9 * x ^ 2 - 3 * x + 1 = 0)
    (hy_root : 3 * y ^ 3 - 9 * y ^ 2 - 3 * y + 1 = 0) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have := pPoly_strictAnti x y hx0 hx1 hy0 hy1 hlt
    linarith
  · exact heq
  · exfalso
    have := pPoly_strictAnti y x hy0 hy1 hx0 hx1 hgt
    linarith

end M181Work
open M181Work

theorem verifiedM181 (hM170 : M170) : M181 := by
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
      j.val ∈ ((rows .g7A)[i.val]?.getD []) → contact X t (q i) (q j) := by
    intro i j hmem
    exact (hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen7⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen7⟩).mpr hmem
  have hncon : ∀ i j : Fin 7,
      j.val ∉ ((rows .g7A)[i.val]?.getD []) → ¬ contact X t (q i) (q j) := by
    intro i j hnmem hc
    exact hnmem ((hp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen7⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen7⟩).mp hc)
  have e01 : contact X t (q 0) (q 1) := hcon 0 1 (by decide)
  have e02 : contact X t (q 0) (q 2) := hcon 0 2 (by decide)
  have e03 : contact X t (q 0) (q 3) := hcon 0 3 (by decide)
  have e04 : contact X t (q 0) (q 4) := hcon 0 4 (by decide)
  have e10 : contact X t (q 1) (q 0) := hcon 1 0 (by decide)
  have e12 : contact X t (q 1) (q 2) := hcon 1 2 (by decide)
  have e13 : contact X t (q 1) (q 3) := hcon 1 3 (by decide)
  have e15 : contact X t (q 1) (q 5) := hcon 1 5 (by decide)
  have e20 : contact X t (q 2) (q 0) := hcon 2 0 (by decide)
  have e21 : contact X t (q 2) (q 1) := hcon 2 1 (by decide)
  have e24 : contact X t (q 2) (q 4) := hcon 2 4 (by decide)
  have e25 : contact X t (q 2) (q 5) := hcon 2 5 (by decide)
  have e30 : contact X t (q 3) (q 0) := hcon 3 0 (by decide)
  have e31 : contact X t (q 3) (q 1) := hcon 3 1 (by decide)
  have e36 : contact X t (q 3) (q 6) := hcon 3 6 (by decide)
  have e40 : contact X t (q 4) (q 0) := hcon 4 0 (by decide)
  have e42 : contact X t (q 4) (q 2) := hcon 4 2 (by decide)
  have e46 : contact X t (q 4) (q 6) := hcon 4 6 (by decide)
  have e51 : contact X t (q 5) (q 1) := hcon 5 1 (by decide)
  have e52 : contact X t (q 5) (q 2) := hcon 5 2 (by decide)
  have e56 : contact X t (q 5) (q 6) := hcon 5 6 (by decide)
  have e63 : contact X t (q 6) (q 3) := hcon 6 3 (by decide)
  have e64 : contact X t (q 6) (q 4) := hcon 6 4 (by decide)
  have e65 : contact X t (q 6) (q 5) := hcon 6 5 (by decide)
  have hf0 : angleAt X t (q 3) (q 1) + angleAt X t (q 1) (q 2) +
      angleAt X t (q 2) (q 4) + angleAt X t (q 4) (q 3) = 2 * Real.pi := by
    refine fan_deg4_cycle (hLoc.fans (q 0) ⟨q 1, e01⟩) (hq_ne (by decide)) (hq_ne (by decide))
      (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide))
      ?_ ?_ ?_ ?_
    · exact hLoc.short (q 3) (q 0) (q 1) (hq_ne (by decide)) e03 e01 (Or.inl e31)
    · exact hLoc.short (q 1) (q 0) (q 2) (hq_ne (by decide)) e01 e02 (Or.inl e12)
    · exact hLoc.short (q 2) (q 0) (q 4) (hq_ne (by decide)) e02 e04 (Or.inl e24)
    · exact hLoc.short (q 4) (q 0) (q 3) (hq_ne (by decide)) e04 e03
        (Or.inr ⟨q 6, ⟨hq_ne (by decide), hq_ne (by decide), e40, e03, e36, e64,
          hncon 4 3 (by decide), hncon 0 6 (by decide)⟩⟩)
  have hf1 : angleAt X t (q 3) (q 0) + angleAt X t (q 0) (q 2) +
      angleAt X t (q 2) (q 5) + angleAt X t (q 5) (q 3) = 2 * Real.pi := by
    refine fan_deg4_cycle (hLoc.fans (q 1) ⟨q 0, e10⟩) (hq_ne (by decide)) (hq_ne (by decide))
      (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide))
      ?_ ?_ ?_ ?_
    · exact hLoc.short (q 3) (q 1) (q 0) (hq_ne (by decide)) e13 e10 (Or.inl e30)
    · exact hLoc.short (q 0) (q 1) (q 2) (hq_ne (by decide)) e10 e12 (Or.inl e02)
    · exact hLoc.short (q 2) (q 1) (q 5) (hq_ne (by decide)) e12 e15 (Or.inl e25)
    · exact hLoc.short (q 5) (q 1) (q 3) (hq_ne (by decide)) e15 e13
        (Or.inr ⟨q 6, ⟨hq_ne (by decide), hq_ne (by decide), e51, e13, e36, e65,
          hncon 5 3 (by decide), hncon 1 6 (by decide)⟩⟩)
  have hf2 : angleAt X t (q 4) (q 0) + angleAt X t (q 0) (q 1) +
      angleAt X t (q 1) (q 5) + angleAt X t (q 5) (q 4) = 2 * Real.pi := by
    refine fan_deg4_cycle (hLoc.fans (q 2) ⟨q 0, e20⟩) (hq_ne (by decide)) (hq_ne (by decide))
      (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide)) (hq_ne (by decide))
      ?_ ?_ ?_ ?_
    · exact hLoc.short (q 4) (q 2) (q 0) (hq_ne (by decide)) e24 e20 (Or.inl e40)
    · exact hLoc.short (q 0) (q 2) (q 1) (hq_ne (by decide)) e20 e21 (Or.inl e01)
    · exact hLoc.short (q 1) (q 2) (q 5) (hq_ne (by decide)) e21 e25 (Or.inl e15)
    · exact hLoc.short (q 5) (q 2) (q 4) (hq_ne (by decide)) e25 e24
        (Or.inr ⟨q 6, ⟨hq_ne (by decide), hq_ne (by decide), e52, e24, e46, e65,
          hncon 5 4 (by decide), hncon 2 6 (by decide)⟩⟩)
  rw [angleAt_contact e31 ht0 ht1, angleAt_contact e12 ht0 ht1, angleAt_contact e24 ht0 ht1,
    angleAt_comm] at hf0
  rw [angleAt_contact e30 ht0 ht1, angleAt_contact e02 ht0 ht1, angleAt_contact e25 ht0 ht1,
    angleAt_comm] at hf1
  rw [angleAt_contact e40 ht0 ht1, angleAt_contact e01 ht0 ht1, angleAt_contact e15 ht0 ht1,
    angleAt_comm] at hf2
  have hN6 : ∀ z : Fin n, contact X t (q 6) z ↔ z = q 3 ∨ z = q 4 ∨ z = q 5 := by
    intro z
    have hz := hp ⟨6, Nat.lt_of_lt_of_le (by decide) hlen7⟩ (p.symm z)
    rw [Equiv.apply_symm_apply] at hz
    have hrow : ((rows .g7A)[6]?.getD []) = [3, 4, 5] := rfl
    rw [hrow] at hz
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
  have hf6 := fan_deg3_sum (hLoc.fans (q 6) ⟨q 3, e63⟩) hN6
  rw [angleAt_comm X t (q 5) (q 3)] at hf6
  have halpha_sum : 9 * alpha t = 4 * Real.pi := by linarith [hf0, hf1, hf2, hf6]
  have h3alpha : 3 * alpha t = Real.pi + Real.pi / 3 := by linarith
  have hcos3 : Real.cos (3 * alpha t) = -(1 / 2) := by
    rw [h3alpha, Real.cos_add, Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, Real.cos_pi_div_three]
    ring
  rw [cos_three_mul_aux, hF.cosine] at hcos3
  have ht_pos1 : 1 + t ≠ 0 := by linarith
  have hpoly : 3 * t ^ 3 - 9 * t ^ 2 - 3 * t + 1 = 0 := by
    have hmul : (4 * (t / (1 + t)) ^ 3 - 3 * (t / (1 + t))) * (2 * (1 + t) ^ 3) =
        -(1 / 2) * (2 * (1 + t) ^ 3) := by rw [hcos3]
    field_simp [ht_pos1] at hmul
    linarith
  rcases hLim with ⟨hn7, hm, _htm⟩ | ⟨_hn8, ht57⟩
  · refine ⟨hn7, ?_⟩
    exact pPoly_injOn ht0.le ht_small.le (by linarith [hm.1]) (by linarith [hm.2.1]) hpoly hm.2.2
  · exfalso
    have hp_val := pPoly_strictAnti (57 / 250) t (by norm_num) (by norm_num)
      ht0.le ht_small.le ht57
    have hp57 : 3 * (57 / 250 : ℝ) ^ 3 - 9 * (57 / 250) ^ 2 - 3 * (57 / 250) + 1 < 0 := by
      norm_num
    linarith

end Sphere.Proofs
