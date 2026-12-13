import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace BigOperators

namespace M183Work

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

private lemma fan_deg3_data_aux {n : ℕ} {X : Points n} {t : ℝ} {v a b c : Fin n}
    (u : Fin 3 → Fin n) (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, contact X t v i ↔ ∃ k, u k = i)
    (hsum : ∑ k : Fin 3, angleAt X t (u k) (u (k + 1)) = 2 * Real.pi)
    (hbound : ∀ k : Fin 3, angleAt X t (u k) (u (k + 1)) < Real.pi)
    (hN : ∀ z, contact X t v z ↔ z = a ∨ z = b ∨ z = c) :
    angleAt X t a b + angleAt X t b c + angleAt X t c a = 2 * Real.pi ∧
      angleAt X t c a < Real.pi := by
  have hu0 : u 0 = a ∨ u 0 = b ∨ u 0 = c := (hN (u 0)).mp ((hu_mem (u 0)).mpr ⟨0, rfl⟩)
  have hu1 : u 1 = a ∨ u 1 = b ∨ u 1 = c := (hN (u 1)).mp ((hu_mem (u 1)).mpr ⟨1, rfl⟩)
  have hu2 : u 2 = a ∨ u 2 = b ∨ u 2 = c := (hN (u 2)).mp ((hu_mem (u 2)).mpr ⟨2, rfl⟩)
  have h01 : u 0 ≠ u 1 := hu_inj.ne (by decide)
  have h02 : u 0 ≠ u 2 := hu_inj.ne (by decide)
  have h12 : u 1 ≠ u 2 := hu_inj.ne (by decide)
  have hb0 : angleAt X t (u 0) (u 1) < Real.pi := hbound 0
  have hb1 : angleAt X t (u 1) (u 2) < Real.pi := hbound 1
  have hb2 : angleAt X t (u 2) (u 0) < Real.pi := hbound 2
  rw [Fin.sum_univ_three] at hsum
  change angleAt X t (u 0) (u 1) + angleAt X t (u 1) (u 2) + angleAt X t (u 2) (u 0) =
    2 * Real.pi at hsum
  rcases hu0 with h0 | h0 | h0 <;> rcases hu1 with h1 | h1 | h1 <;> rcases hu2 with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at h01 h02 h12 hsum hb0 hb1 hb2
  all_goals first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | exact ⟨hsum, hb2⟩
    | exact ⟨by rw [← hsum, angleAt_comm X t a c, angleAt_comm X t c b, angleAt_comm X t b a]; ring,
        by rw [angleAt_comm]; first | exact hb0 | exact hb1 | exact hb2⟩
    | exact ⟨by rw [← hsum]; ring, by first | exact hb0 | exact hb1⟩

private lemma fan_deg3_data {n : ℕ} {X : Points n} {t : ℝ} {v a b c : Fin n}
    (hFan : Fan X t v)
    (hN : ∀ z, contact X t v z ↔ z = a ∨ z = b ∨ z = c) :
    angleAt X t a b + angleAt X t b c + angleAt X t c a = 2 * Real.pi ∧
      angleAt X t c a < Real.pi := by
  rcases hFan with ⟨d, _hd, u, hd34, hu_inj, hu_mem, _, hsum, hbound⟩
  rcases hd34 with rfl | rfl
  · exact fan_deg3_data_aux u hu_inj hu_mem hsum (fun k => (hbound k).2.1) hN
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

private lemma realizes_fin8 {D : Diagram} {n : ℕ} {X : Points n} {t : ℝ}
    (hlen : (rows D).length = 8)
    (hLim : Limits n t) (hReal : Realizes (contact X t) D) :
    n = 8 := by
  rcases hLim with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exfalso
    have h := hReal.1
    rw [hlen] at h
    omega
  · rfl

private lemma sq_of_table {D : Diagram} {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hp : ∀ i j : Fin 8, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    {a b c d : Fin 8} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : b.val ∈ ((rows D)[a.val]?.getD []))
    (hbc : c.val ∈ ((rows D)[b.val]?.getD []))
    (hcd : d.val ∈ ((rows D)[c.val]?.getD []))
    (hda : a.val ∈ ((rows D)[d.val]?.getD []))
    (hnac : c.val ∉ ((rows D)[a.val]?.getD []))
    (hnbd : d.val ∉ ((rows D)[b.val]?.getD [])) :
    SquareContact X t (p a) (p b) (p c) (p d) :=
  ⟨p.injective.ne hac, p.injective.ne hbd,
    (hp a b).mpr hab, (hp b c).mpr hbc, (hp c d).mpr hcd, (hp d a).mpr hda,
    fun h => hnac ((hp a c).mp h), fun h => hnbd ((hp b d).mp h)⟩

private lemma fan_deg3_of_row {D : Diagram} {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hLoc : LocalFacts X t)
    (hp : ∀ i j : Fin 8, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    (v a b c : Fin 8)
    (hva : a.val ∈ ((rows D)[v.val]?.getD []))
    (hrow : ((rows D)[v.val]?.getD []) = [a.val, b.val, c.val]) :
    angleAt X t (p a) (p b) + angleAt X t (p b) (p c) + angleAt X t (p c) (p a) = 2 * Real.pi ∧
      angleAt X t (p c) (p a) < Real.pi := by
  refine fan_deg3_data (hLoc.fans (p v) ⟨p a, (hp v a).mpr hva⟩) ?_
  intro z
  have hz := hp v (p.symm z)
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
    rcases hzq with rfl | rfl | rfl <;> simp

private lemma short_edge {D : Diagram} {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hLoc : LocalFacts X t)
    (hp : ∀ i j : Fin 8, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    {x v y : Fin 8} (hxy : x ≠ y)
    (hvx : x.val ∈ ((rows D)[v.val]?.getD []))
    (hvy : y.val ∈ ((rows D)[v.val]?.getD []))
    (he : y.val ∈ ((rows D)[x.val]?.getD [])) :
    NextRay X t (p x) (p v) (p y) ∨ NextRay X t (p y) (p v) (p x) :=
  hLoc.short (p x) (p v) (p y) (p.injective.ne hxy) ((hp v x).mpr hvx) ((hp v y).mpr hvy)
    (Or.inl ((hp x y).mpr he))

private lemma short_sq {D : Diagram} {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hLoc : LocalFacts X t)
    (hp : ∀ i j : Fin 8, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    {x v y : Fin 8} (d : Fin 8) (hxy : x ≠ y) (hvd : v ≠ d)
    (hxv : v.val ∈ ((rows D)[x.val]?.getD []))
    (hvy : y.val ∈ ((rows D)[v.val]?.getD []))
    (hyd : d.val ∈ ((rows D)[y.val]?.getD []))
    (hdx : x.val ∈ ((rows D)[d.val]?.getD []))
    (hnxy : y.val ∉ ((rows D)[x.val]?.getD []))
    (hnvd : d.val ∉ ((rows D)[v.val]?.getD [])) :
    NextRay X t (p x) (p v) (p y) ∨ NextRay X t (p y) (p v) (p x) :=
  hLoc.short (p x) (p v) (p y) (p.injective.ne hxy)
    (by
      have hxv' : contact X t (p x) (p v) := (hp x v).mpr hxv
      exact ⟨hxv'.1.symm, by rw [real_inner_comm]; exact hxv'.2⟩)
    ((hp v y).mpr hvy)
    (Or.inr ⟨p d, sq_of_table hp hxy hvd hxv hvy hyd hdx hnxy hnvd⟩)

end M183Work
open M183Work

theorem verifiedM183 (hM170 : M170) (hM178 : M178) : M183 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8A) rfl hLim hReal
    subst hn8
    refine ⟨rfl, ?_⟩
    have ht0 : 0 < t := hSt.pos
    have htq : t ≤ codeQ := hSt.upper
    have hF := hM170 t ht0 htq
    have hC := hM178 t ht0 htq
    have ht1 : t < 1 := lt_trans hF.small (by norm_num)
    rcases hReal with ⟨_, p, hp⟩
    have hf0 : angleAt X t (p 3) (p 1) + angleAt X t (p 1) (p 2) +
        angleAt X t (p 2) (p 4) + angleAt X t (p 4) (p 3) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 0) ⟨p 1, (hp 0 1).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    have hf3 : angleAt X t (p 0) (p 1) + angleAt X t (p 1) (p 5) +
        angleAt X t (p 5) (p 7) + angleAt X t (p 7) (p 0) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 3) ⟨p 0, (hp 3 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 3 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 2).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 2 4).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf0
    rw [angleAt_contact ((hp 0 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 5).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 5 7).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf3
    have h34 : angleAt X t (p 3) (p 4) = beta t := by dsimp [beta]; linarith
    have h07 : angleAt X t (p 0) (p 7) = beta t := by dsimp [beta]; linarith
    have sq3047 := sq_of_table hp (a := 3) (b := 0) (c := 4) (d := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hSq := (hLoc.squares (p 3) (p 0) (p 4) (p 7) sq3047).2.2
    rw [h34, h07] at hSq
    exact hC.imageEq.mp hSq.symm
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8B) rfl hLim hReal
    subst hn8
    have ht0 : 0 < t := hSt.pos
    have htq : t ≤ codeQ := hSt.upper
    have hF := hM170 t ht0 htq
    have ht1 : t < 1 := lt_trans hF.small (by norm_num)
    rcases hReal with ⟨_, p, hp⟩
    have hf3 : angleAt X t (p 0) (p 1) + angleAt X t (p 1) (p 5) +
        angleAt X t (p 5) (p 7) + angleAt X t (p 7) (p 0) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 3) ⟨p 0, (hp 3 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 0 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 5).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 5 7).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf3
    have h07 : angleAt X t (p 0) (p 7) = beta t := by dsimp [beta]; linarith
    have hf4 : angleAt X t (p 6) (p 2) + angleAt X t (p 2) (p 0) +
        angleAt X t (p 0) (p 7) + angleAt X t (p 7) (p 6) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 4) ⟨p 0, (hp 4 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_sq hLoc hp 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 6 2).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 2 0).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 7) (p 6)] at hf4
    have h67_eq : angleAt X t (p 6) (p 7) = alpha t := by
      dsimp [beta] at h07
      linarith
    have sq6475 := sq_of_table hp (a := 6) (b := 4) (c := 7) (d := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hlt := (hLoc.squares (p 6) (p 4) (p 7) (p 5) sq6475).1
    linarith
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8C) rfl hLim hReal
    subst hn8
    have ht0 : 0 < t := hSt.pos
    have htq : t ≤ codeQ := hSt.upper
    have hF := hM170 t ht0 htq
    have hC := hM178 t ht0 htq
    have ht1 : t < 1 := lt_trans hF.small (by norm_num)
    rcases hReal with ⟨_, p, hp⟩
    have hf0 : angleAt X t (p 3) (p 1) + angleAt X t (p 1) (p 2) +
        angleAt X t (p 2) (p 4) + angleAt X t (p 4) (p 3) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 0) ⟨p 1, (hp 0 1).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    have hf1 : angleAt X t (p 3) (p 0) + angleAt X t (p 0) (p 2) +
        angleAt X t (p 2) (p 5) + angleAt X t (p 5) (p 3) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 1) ⟨p 0, (hp 1 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 3 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 2).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 2 4).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf0
    rw [angleAt_contact ((hp 3 0).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 0 2).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 2 5).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf1
    have h34 : angleAt X t (p 3) (p 4) = beta t := by dsimp [beta]; linarith
    have h35 : angleAt X t (p 3) (p 5) = beta t := by dsimp [beta]; linarith
    have sq3046 := sq_of_table hp (a := 3) (b := 0) (c := 4) (d := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq3157 := sq_of_table hp (a := 3) (b := 1) (c := 5) (d := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h06 : angleAt X t (p 0) (p 6) = adjacentAngle t (beta t) := by
      rw [← h34]
      exact (hLoc.squares (p 3) (p 0) (p 4) (p 6) sq3046).2.2
    have h17 : angleAt X t (p 1) (p 7) = adjacentAngle t (beta t) := by
      rw [← h35]
      exact (hLoc.squares (p 3) (p 1) (p 5) (p 7) sq3157).2.2
    have hf3 : angleAt X t (p 1) (p 0) + angleAt X t (p 0) (p 6) +
        angleAt X t (p 6) (p 7) + angleAt X t (p 7) (p 1) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 3) ⟨p 0, (hp 3 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 1 0).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 6 7).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 7) (p 1), h06, h17] at hf3
    have hb_le := hC.leImage
    have ha_lt := hF.range.2
    dsimp only [beta] at hb_le hf3
    linarith
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8D) rfl hLim hReal
    subst hn8
    have ht0 : 0 < t := hSt.pos
    have htq : t ≤ codeQ := hSt.upper
    have hF := hM170 t ht0 htq
    have ht1 : t < 1 := lt_trans hF.small (by norm_num)
    rcases hReal with ⟨_, p, hp⟩
    have hf0 : angleAt X t (p 3) (p 1) + angleAt X t (p 1) (p 2) +
        angleAt X t (p 2) (p 4) + angleAt X t (p 4) (p 3) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 0) ⟨p 1, (hp 0 1).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    have hf1 : angleAt X t (p 2) (p 0) + angleAt X t (p 0) (p 3) +
        angleAt X t (p 3) (p 5) + angleAt X t (p 5) (p 2) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 1) ⟨p 0, (hp 1 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 3 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 2).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 2 4).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf0
    rw [angleAt_contact ((hp 2 0).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 0 3).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 3 5).mpr (by decide)) ht0 ht1,
      angleAt_comm] at hf1
    have h34 : angleAt X t (p 3) (p 4) = beta t := by dsimp [beta]; linarith
    have h25 : angleAt X t (p 2) (p 5) = beta t := by dsimp [beta]; linarith
    have sq3047 := sq_of_table hp (a := 3) (b := 0) (c := 4) (d := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq2156 := sq_of_table hp (a := 2) (b := 1) (c := 5) (d := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h07 : angleAt X t (p 0) (p 7) = adjacentAngle t (beta t) := by
      rw [← h34]
      exact (hLoc.squares (p 3) (p 0) (p 4) (p 7) sq3047).2.2
    have h16 : angleAt X t (p 1) (p 6) = adjacentAngle t (beta t) := by
      rw [← h25]
      exact (hLoc.squares (p 2) (p 1) (p 5) (p 6) sq2156).2.2
    have hf2 : angleAt X t (p 4) (p 0) + angleAt X t (p 0) (p 1) +
        angleAt X t (p 1) (p 6) + angleAt X t (p 6) (p 4) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 2) ⟨p 0, (hp 2 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_sq hLoc hp 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    have hf3 : angleAt X t (p 5) (p 1) + angleAt X t (p 1) (p 0) +
        angleAt X t (p 0) (p 7) + angleAt X t (p 7) (p 5) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 3) ⟨p 0, (hp 3 0).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_sq hLoc hp 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 4 0).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 0 1).mpr (by decide)) ht0 ht1,
      h16, angleAt_comm X t (p 6) (p 4)] at hf2
    rw [angleAt_contact ((hp 5 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 0).mpr (by decide)) ht0 ht1,
      h07, angleAt_comm X t (p 7) (p 5)] at hf3
    have hf4 := (fan_deg3_of_row hLoc hp 4 0 2 7 (by decide) rfl).1
    rw [angleAt_contact ((hp 0 2).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 7) (p 0), h07] at hf4
    have hf6 := (fan_deg3_of_row hLoc hp 6 2 5 7 (by decide) rfl).1
    rw [h25, angleAt_comm X t (p 7) (p 2)] at hf6
    dsimp only [beta] at h25 hf2 hf3 hf4 hf6
    have h_adj_eq : adjacentAngle t (2 * Real.pi - 3 * alpha t) = 2 * Real.pi - 3 * alpha t := by
      linarith [hf3, hf4, hf6]
    have h46_eq : angleAt X t (p 4) (p 6) = alpha t := by
      linarith [hf2, h_adj_eq]
    have sq4267 := sq_of_table hp (a := 4) (b := 2) (c := 6) (d := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hlt := (hLoc.squares (p 4) (p 2) (p 6) (p 7) sq4267).1
    linarith
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8E) rfl hLim hReal
    subst hn8
    have ht0 : 0 < t := hSt.pos
    have htq : t ≤ codeQ := hSt.upper
    have hF := hM170 t ht0 htq
    have ht1 : t < 1 := lt_trans hF.small (by norm_num)
    rcases hReal with ⟨_, p, hp⟩
    have hf0 : angleAt X t (p 4) (p 1) + angleAt X t (p 1) (p 2) +
        angleAt X t (p 2) (p 5) + angleAt X t (p 5) (p 4) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 0) ⟨p 1, (hp 0 1).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    have hf3 : angleAt X t (p 4) (p 6) + angleAt X t (p 6) (p 7) +
        angleAt X t (p 7) (p 5) + angleAt X t (p 5) (p 4) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 3) ⟨p 4, (hp 3 4).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_sq hLoc hp 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_sq hLoc hp 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 4 1).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 1 2).mpr (by decide)) ht0 ht1,
      angleAt_contact ((hp 2 5).mpr (by decide)) ht0 ht1] at hf0
    rw [angleAt_contact ((hp 6 7).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 7) (p 5)] at hf3
    have hsum46_57 : angleAt X t (p 4) (p 6) + angleAt X t (p 5) (p 7) = 2 * alpha t := by
      linarith [hf0, hf3]
    have sq4163 := sq_of_table hp (a := 4) (b := 1) (c := 6) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq5273 := sq_of_table hp (a := 5) (b := 2) (c := 7) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hlt1 := (hLoc.squares (p 4) (p 1) (p 6) (p 3) sq4163).1
    have hlt2 := (hLoc.squares (p 5) (p 2) (p 7) (p 3) sq5273).1
    linarith
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8I) rfl hLim hReal
    subst hn8
    have ht0 : 0 < t := hSt.pos
    have htq : t ≤ codeQ := hSt.upper
    have hF := hM170 t ht0 htq
    have ht1 : t < 1 := lt_trans hF.small (by norm_num)
    rcases hReal with ⟨_, p, hp⟩
    have hf4 := fan_deg3_of_row hLoc hp 4 0 2 6 (by decide) rfl
    have hf5 := fan_deg3_of_row hLoc hp 5 0 3 7 (by decide) rfl
    rw [angleAt_contact ((hp 0 2).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 6) (p 0)] at hf4
    rw [angleAt_contact ((hp 0 3).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 7) (p 0)] at hf5
    have h26_gt : Real.pi - alpha t < angleAt X t (p 2) (p 6) := by linarith [hf4.1, hf4.2]
    have h37_gt : Real.pi - alpha t < angleAt X t (p 3) (p 7) := by linarith [hf5.1, hf5.2]
    have hf1 : angleAt X t (p 2) (p 3) + angleAt X t (p 3) (p 7) +
        angleAt X t (p 7) (p 6) + angleAt X t (p 6) (p 2) = 2 * Real.pi :=
      fan_deg4_cycle (hLoc.fans (p 1) ⟨p 2, (hp 1 2).mpr (by decide)⟩)
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (short_sq hLoc hp 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_sq hLoc hp 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
        (short_edge hLoc hp (by decide) (by decide) (by decide) (by decide))
        (short_sq hLoc hp 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    rw [angleAt_contact ((hp 7 6).mpr (by decide)) ht0 ht1,
      angleAt_comm X t (p 6) (p 2)] at hf1
    have sq2031 := sq_of_table hp (a := 2) (b := 0) (c := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h23_gt := (hLoc.squares (p 2) (p 0) (p 3) (p 1) sq2031).1
    linarith

end Sphere.Proofs
