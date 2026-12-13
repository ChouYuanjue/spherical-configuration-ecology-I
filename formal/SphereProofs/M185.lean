import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamCases
import SphereTasks.Part1TamLocal

noncomputable section
namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace

namespace M185Work

private lemma maxLe_of_maxEq {n : ℕ} {X : Points n} {t : ℝ} (hM : MaxEq X t) :
    MaxLe X t := hM.1

private lemma contact_symm {n : ℕ} {X : Points n} {t : ℝ} {a b : Fin n}
    (h : contact X t a b) : contact X t b a :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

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

private lemma next_succ_eq {n : ℕ} {X : Points n} {t : ℝ}
    (hU : ∀ a b, contact X t a b → (∃! c, NextRay X t a b c) ∧ (∃! c, NextRay X t c a b))
    {a v b₁ b₂ : Fin n} (h1 : NextRay X t a v b₁) (h2 : NextRay X t a v b₂) :
    b₁ = b₂ := by
  rcases (hU a v (contact_symm h1.1)).1 with ⟨c, _, hc⟩
  exact (hc b₁ h1).trans (hc b₂ h2).symm

private lemma next_pred_eq {n : ℕ} {X : Points n} {t : ℝ}
    (hU : ∀ a b, contact X t a b → (∃! c, NextRay X t a b c) ∧ (∃! c, NextRay X t c a b))
    {a₁ a₂ v b : Fin n} (h1 : NextRay X t a₁ v b) (h2 : NextRay X t a₂ v b) :
    a₁ = a₂ := by
  rcases (hU v b h1.2.1).2 with ⟨c, _, hc⟩
  exact (hc a₁ h1).trans (hc a₂ h2).symm

private lemma sq_of_table {D : Diagram} {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hp : ∀ i j : Fin 8, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    (a b c d : Fin 8) (hac : a ≠ c) (hbd : b ≠ d)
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

private lemma fan_deg3_next_aux {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    {v a b c : Fin 8} (u : Fin 3 → Fin 8)
    (hu_inj : Function.Injective u)
    (hu_mem : ∀ i, contact X t (p v) i ↔ ∃ k, u k = i)
    (hu_next : ∀ i j, NextRay X t i (p v) j ↔ ∃ k : Fin 3, u k = i ∧ u (k + 1) = j)
    (hN : ∀ z, contact X t (p v) z ↔ z = p a ∨ z = p b ∨ z = p c)
    (hnext : NextRay X t (p a) (p v) (p b)) :
    NextRay X t (p b) (p v) (p c) ∧ NextRay X t (p c) (p v) (p a) := by
  obtain ⟨k, hk0, hk1⟩ := (hu_next (p a) (p b)).mp hnext
  have hu2 : u (k + 2) = p c := by
    have hmem : u (k + 2) = p a ∨ u (k + 2) = p b ∨ u (k + 2) = p c :=
      (hN _).mp ((hu_mem _).mpr ⟨k + 2, rfl⟩)
    have hne0 : u (k + 2) ≠ u k := hu_inj.ne (by fin_cases k <;> decide)
    have hne1 : u (k + 2) ≠ u (k + 1) := hu_inj.ne (by fin_cases k <;> decide)
    rcases hmem with h | h | h
    · exfalso; exact hne0 (h.trans hk0.symm)
    · exfalso; exact hne1 (h.trans hk1.symm)
    · exact h
  have hadd : (k + 2) + 1 = k := by fin_cases k <;> decide
  exact ⟨(hu_next (p b) (p c)).mpr ⟨k + 1, hk1, by rw [add_assoc]; exact hu2⟩,
    (hu_next (p c) (p a)).mpr ⟨k + 2, hu2, by rw [hadd]; exact hk0⟩⟩

private lemma fan_deg3_next_of_row {D : Diagram} {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hLoc : LocalFacts X t)
    (hp : ∀ i j : Fin 8, contact X t (p i) (p j) ↔ j.val ∈ ((rows D)[i.val]?.getD []))
    (v a b c : Fin 8)
    (hmem : ∀ z : Fin 8, z.val ∈ ((rows D)[v.val]?.getD []) ↔ z = a ∨ z = b ∨ z = c)
    (hnext : NextRay X t (p a) (p v) (p b)) :
    NextRay X t (p b) (p v) (p c) ∧ NextRay X t (p c) (p v) (p a) := by
  have hva : a.val ∈ ((rows D)[v.val]?.getD []) := (hmem a).mpr (Or.inl rfl)
  have hN : ∀ z, contact X t (p v) z ↔ z = p a ∨ z = p b ∨ z = p c := by
    intro z
    have hz := hp v (p.symm z)
    rw [Equiv.apply_symm_apply, hmem (p.symm z)] at hz
    constructor
    · intro hcz
      rcases hz.mp hcz with h | h | h
      · left; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p h)
      · right; left; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p h)
      · right; right; exact (Equiv.apply_symm_apply p z).symm.trans (congrArg p h)
    · intro hzq
      apply hz.mpr
      rcases hzq with rfl | rfl | rfl <;> simp
  rcases hLoc.fans (p v) ⟨p a, (hp v a).mpr hva⟩ with ⟨d, _hd, u, hd34, hu_inj, hu_mem, hu_next, _, _⟩
  rcases hd34 with rfl | rfl
  · exact fan_deg3_next_aux u hu_inj hu_mem hu_next hN hnext
  · exfalso
    have hsub : Finset.univ.image u ⊆ ({p a, p b, p c} : Finset (Fin 8)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      have hk := (hN (u k)).mp ((hu_mem (u k)).mpr ⟨k, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hk
    have hcard_img : (Finset.univ.image u).card = 4 := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_set : ({p a, p b, p c} : Finset (Fin 8)).card ≤ 3 := by
      linarith [Finset.card_insert_le (p a) {p b, p c}, Finset.card_insert_le (p b) {p c},
        Finset.card_singleton (p c)]
    have hle := Finset.card_le_card hsub
    omega

private lemma kill_five_cycle {X : Points 8} {t : ℝ} {p : Equiv.Perm (Fin 8)}
    (hSt : Stable X t) (hM177 : M177)
    (i0 i1 i2 i3 i4 : Fin 8)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h04 : i0 ≠ i4)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    (hn0 : NextRay X t (p i4) (p i0) (p i1))
    (hn1 : NextRay X t (p i0) (p i1) (p i2))
    (hn2 : NextRay X t (p i1) (p i2) (p i3))
    (hn3 : NextRay X t (p i2) (p i3) (p i4))
    (hn4 : NextRay X t (p i3) (p i4) (p i0)) :
    False := by
  let idx : Fin 5 → Fin 8 := fun k => match k.val with
    | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | _ => i4
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [idx] at hab
    all_goals first
      | rfl
      | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h03 | exact absurd hab h04
      | exact absurd hab h12 | exact absurd hab h13 | exact absurd hab h14
      | exact absurd hab h23 | exact absurd hab h24 | exact absurd hab h34
      | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h03 | exact absurd hab.symm h04
      | exact absurd hab.symm h12 | exact absurd hab.symm h13 | exact absurd hab.symm h14
      | exact absurd hab.symm h23 | exact absurd hab.symm h24 | exact absurd hab.symm h34
  let Y : Points 5 := fun k => X (p (idx k))
  have hY_inj : Function.Injective Y := hSt.config.1.comp (p.injective.comp hidx_inj)
  have hY_cfg : Configuration Y := ⟨hY_inj, fun k => hSt.config.2 _⟩
  have hY_max : MaxLe Y t := by
    intro a b hab
    have hne : p (idx a) ≠ p (idx b) := (p.injective.comp hidx_inj).ne hab.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact maxLe_of_maxEq hSt.attained _ _ hlt
    · rw [real_inner_comm]
      exact maxLe_of_maxEq hSt.attained _ _ hgt
  have hY_edge : ∀ k : Fin 5, ⟪Y k, Y (k + 1)⟫ = t := by
    intro k
    fin_cases k
    · exact hn0.2.1.2
    · exact hn1.2.1.2
    · exact hn2.2.1.2
    · exact hn3.2.1.2
    · exact hn4.2.1.2
  have hY_det : ∀ k : Fin 5, 0 < turnDet (Y k) (Y (k + 1)) (Y (k + 2)) := by
    intro k
    fin_cases k
    · exact hn1.2.2.1
    · exact hn2.2.2.1
    · exact hn3.2.2.1
    · exact hn4.2.2.1
    · exact hn0.2.2.1
  exact hM177 Y t hY_cfg hY_max hSt.pos hSt.upper hY_edge hY_det

end M185Work
open M185Work

theorem verifiedM185 (hM158 : M158) (hM177 : M177) : M185 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8H) rfl hLim hReal
    subst hn8
    rcases hReal with ⟨_, p, hp⟩
    rcases hM158 X t hSt with ⟨hU, hTri, hSq⟩
    have sq0153 := sq_of_table hp 0 1 5 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq0472 := sq_of_table hp 0 4 7 2 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq1276 := sq_of_table hp 1 2 7 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hSq _ _ _ _ sq0153 with ⟨h015, h153, h530, h301⟩ | ⟨h510, h103, h035, h351⟩
    · have htri012 : NextRay X t (p 2) (p 1) (p 0) ∧ NextRay X t (p 1) (p 0) (p 2) ∧
          NextRay X t (p 0) (p 2) (p 1) := by
        rcases hTri _ _ _ ((hp 0 1).mpr (by decide)) ((hp 1 2).mpr (by decide))
            ((hp 2 0).mpr (by decide)) with ⟨h012, _, _⟩ | h
        · exact absurd (next_succ_eq hU h012 h015) (p.injective.ne (by decide))
        · exact h
      have htri034 : NextRay X t (p 0) (p 3) (p 4) ∧ NextRay X t (p 3) (p 4) (p 0) ∧
          NextRay X t (p 4) (p 0) (p 3) := by
        rcases hTri _ _ _ ((hp 0 3).mpr (by decide)) ((hp 3 4).mpr (by decide))
            ((hp 4 0).mpr (by decide)) with h | ⟨_, h304, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h304 h301) (p.injective.ne (by decide))
      have htri156 : NextRay X t (p 6) (p 5) (p 1) ∧ NextRay X t (p 5) (p 1) (p 6) ∧
          NextRay X t (p 1) (p 6) (p 5) := by
        rcases hTri _ _ _ ((hp 1 5).mpr (by decide)) ((hp 5 6).mpr (by decide))
            ((hp 6 1).mpr (by decide)) with ⟨h156, _, _⟩ | h
        · exact absurd (next_succ_eq hU h156 h153) (p.injective.ne (by decide))
        · exact h
      have hsq0472 : NextRay X t (p 0) (p 4) (p 7) ∧ NextRay X t (p 4) (p 7) (p 2) ∧
          NextRay X t (p 7) (p 2) (p 0) ∧ NextRay X t (p 2) (p 0) (p 4) := by
        rcases hSq _ _ _ _ sq0472 with h | ⟨_, h402, _, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h402 htri034.2.2) (p.injective.ne (by decide))
      have hsq1276 : NextRay X t (p 1) (p 2) (p 7) ∧ NextRay X t (p 2) (p 7) (p 6) ∧
          NextRay X t (p 7) (p 6) (p 1) ∧ NextRay X t (p 6) (p 1) (p 2) := by
        rcases hSq _ _ _ _ sq1276 with h | ⟨_, h216, _, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h216 htri012.1) (p.injective.ne (by decide))
      have hf3 := (fan_deg3_next_of_row hLoc hp 3 0 4 5 (by decide) htri034.1).1
      have hf5 := (fan_deg3_next_of_row hLoc hp 5 1 3 6 (by decide) h153).1
      have hf6 := (fan_deg3_next_of_row hLoc hp 6 1 5 7 (by decide) htri156.2.2).1
      have hf7 := (fan_deg3_next_of_row hLoc hp 7 2 6 4 (by decide) hsq1276.2.1).1
      have hf4 := (fan_deg3_next_of_row hLoc hp 4 0 7 3 (by decide) hsq0472.1).1
      exact kill_five_cycle hSt hM177 3 5 6 7 4
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        hf3 hf5 hf6 hf7 hf4
    · have htri012 : NextRay X t (p 0) (p 1) (p 2) ∧ NextRay X t (p 1) (p 2) (p 0) ∧
          NextRay X t (p 2) (p 0) (p 1) := by
        rcases hTri _ _ _ ((hp 0 1).mpr (by decide)) ((hp 1 2).mpr (by decide))
            ((hp 2 0).mpr (by decide)) with h | ⟨h210, _, _⟩
        · exact h
        · exact absurd (next_pred_eq hU h210 h510) (p.injective.ne (by decide))
      have htri034 : NextRay X t (p 4) (p 3) (p 0) ∧ NextRay X t (p 3) (p 0) (p 4) ∧
          NextRay X t (p 0) (p 4) (p 3) := by
        rcases hTri _ _ _ ((hp 0 3).mpr (by decide)) ((hp 3 4).mpr (by decide))
            ((hp 4 0).mpr (by decide)) with ⟨_, h340, h403⟩ | h
        · exact absurd (next_pred_eq hU h403 h103) (p.injective.ne (by decide))
        · exact h
      have htri156 : NextRay X t (p 1) (p 5) (p 6) ∧ NextRay X t (p 5) (p 6) (p 1) ∧
          NextRay X t (p 6) (p 1) (p 5) := by
        rcases hTri _ _ _ ((hp 1 5).mpr (by decide)) ((hp 5 6).mpr (by decide))
            ((hp 6 1).mpr (by decide)) with h | ⟨h651, h516, _⟩
        · exact h
        · exact absurd (next_pred_eq hU h651 h351) (p.injective.ne (by decide))
      have hsq0472 : NextRay X t (p 7) (p 4) (p 0) ∧ NextRay X t (p 4) (p 0) (p 2) ∧
          NextRay X t (p 0) (p 2) (p 7) ∧ NextRay X t (p 2) (p 7) (p 4) := by
        rcases hSq _ _ _ _ sq0472 with ⟨_, _, h720, h204⟩ | h
        · exact absurd (next_succ_eq hU h204 htri012.2.2) (p.injective.ne (by decide))
        · exact h
      have hsq1276 : NextRay X t (p 7) (p 2) (p 1) ∧ NextRay X t (p 2) (p 1) (p 6) ∧
          NextRay X t (p 1) (p 6) (p 7) ∧ NextRay X t (p 6) (p 7) (p 2) := by
        rcases hSq _ _ _ _ sq1276 with ⟨_, _, _, h612⟩ | h
        · exact absurd (next_succ_eq hU h612 htri156.2.2) (p.injective.ne (by decide))
        · exact h
      have hf4 := (fan_deg3_next_of_row hLoc hp 4 0 3 7 (by decide) htri034.2.2).1
      have hf7 := (fan_deg3_next_of_row hLoc hp 7 2 4 6 (by decide) hsq0472.2.2.2).1
      have hf6 := (fan_deg3_next_of_row hLoc hp 6 1 7 5 (by decide) hsq1276.2.2.1).1
      have hf5 := (fan_deg3_next_of_row hLoc hp 5 1 6 3 (by decide) htri156.1).1
      have hf3 := (fan_deg3_next_of_row hLoc hp 3 0 5 4 (by decide) h035).1
      exact kill_five_cycle hSt hM177 4 7 6 5 3
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        hf4 hf7 hf6 hf5 hf3
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8K) rfl hLim hReal
    subst hn8
    rcases hReal with ⟨_, p, hp⟩
    rcases hM158 X t hSt with ⟨hU, hTri, hSq⟩
    have sq0143 := sq_of_table hp 0 1 4 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq3476 := sq_of_table hp 3 4 7 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hSq _ _ _ _ sq0143 with ⟨h014, h143, h430, h301⟩ | ⟨h410, h103, h034, h341⟩
    · have htri012 : NextRay X t (p 2) (p 1) (p 0) ∧ NextRay X t (p 1) (p 0) (p 2) ∧
          NextRay X t (p 0) (p 2) (p 1) := by
        rcases hTri _ _ _ ((hp 0 1).mpr (by decide)) ((hp 1 2).mpr (by decide))
            ((hp 2 0).mpr (by decide)) with ⟨h012, _, _⟩ | h
        · exact absurd (next_succ_eq hU h012 h014) (p.injective.ne (by decide))
        · exact h
      have hsq3476 : NextRay X t (p 3) (p 4) (p 7) ∧ NextRay X t (p 4) (p 7) (p 6) ∧
          NextRay X t (p 7) (p 6) (p 3) ∧ NextRay X t (p 6) (p 3) (p 4) := by
        rcases hSq _ _ _ _ sq3476 with h | ⟨_, h436, _, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h436 h430) (p.injective.ne (by decide))
      have hf7_3 := (fan_deg3_next_of_row hLoc hp 7 4 6 5 (by decide) hsq3476.2.1).2
      have htri675 : NextRay X t (p 6) (p 7) (p 5) ∧ NextRay X t (p 7) (p 5) (p 6) ∧
          NextRay X t (p 5) (p 6) (p 7) := by
        rcases hTri _ _ _ ((hp 6 7).mpr (by decide)) ((hp 7 5).mpr (by decide))
            ((hp 5 6).mpr (by decide)) with h | ⟨h576, _, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h576 hf7_3) (p.injective.ne (by decide))
      have hf2 := (fan_deg3_next_of_row hLoc hp 2 0 1 5 (by decide) htri012.2.2).2
      have hf0 := (fan_deg3_next_of_row hLoc hp 0 1 2 3 (by decide) htri012.2.1).1
      have hf3 := (fan_deg3_next_of_row hLoc hp 3 6 4 0 (by decide) hsq3476.2.2.2).2
      have hf6 := (fan_deg3_next_of_row hLoc hp 6 5 7 3 (by decide) htri675.2.2).2
      have hf5 := (fan_deg3_next_of_row hLoc hp 5 7 6 2 (by decide) htri675.2.1).1
      exact kill_five_cycle hSt hM177 2 0 3 6 5
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        hf2 hf0 hf3 hf6 hf5
    · have htri012 : NextRay X t (p 0) (p 1) (p 2) ∧ NextRay X t (p 1) (p 2) (p 0) ∧
          NextRay X t (p 2) (p 0) (p 1) := by
        rcases hTri _ _ _ ((hp 0 1).mpr (by decide)) ((hp 1 2).mpr (by decide))
            ((hp 2 0).mpr (by decide)) with h | ⟨h210, _, _⟩
        · exact h
        · exact absurd (next_pred_eq hU h210 h410) (p.injective.ne (by decide))
      have hsq3476 : NextRay X t (p 7) (p 4) (p 3) ∧ NextRay X t (p 4) (p 3) (p 6) ∧
          NextRay X t (p 3) (p 6) (p 7) ∧ NextRay X t (p 6) (p 7) (p 4) := by
        rcases hSq _ _ _ _ sq3476 with ⟨_, _, _, h634⟩ | h
        · exact absurd (next_pred_eq hU h634 h034) (p.injective.ne (by decide))
        · exact h
      have hf7_3 := (fan_deg3_next_of_row hLoc hp 7 6 4 5 (by decide) hsq3476.2.2.2).1
      have htri675 : NextRay X t (p 5) (p 7) (p 6) ∧ NextRay X t (p 7) (p 6) (p 5) ∧
          NextRay X t (p 6) (p 5) (p 7) := by
        rcases hTri _ _ _ ((hp 6 7).mpr (by decide)) ((hp 7 5).mpr (by decide))
            ((hp 5 6).mpr (by decide)) with ⟨h675, _, _⟩ | h
        · exact absurd (next_pred_eq hU h675 hf7_3) (p.injective.ne (by decide))
        · exact h
      have hf5 := (fan_deg3_next_of_row hLoc hp 5 6 7 2 (by decide) htri675.2.2).2
      have hf6 := (fan_deg3_next_of_row hLoc hp 6 7 5 3 (by decide) htri675.2.1).1
      have hf3 := (fan_deg3_next_of_row hLoc hp 3 4 6 0 (by decide) hsq3476.2.1).1
      have hf0 := (fan_deg3_next_of_row hLoc hp 0 1 3 2 (by decide) h103).1
      have hf2 := (fan_deg3_next_of_row hLoc hp 2 1 0 5 (by decide) htri012.2.1).1
      exact kill_five_cycle hSt hM177 5 6 3 0 2
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        hf5 hf6 hf3 hf0 hf2
  · intro n X t hSt hLim hLoc hReal
    have hn8 : n = 8 := realizes_fin8 (D := .g8M) rfl hLim hReal
    subst hn8
    rcases hReal with ⟨_, p, hp⟩
    rcases hM158 X t hSt with ⟨hU, _, hSq⟩
    have sq0142 := sq_of_table hp 0 1 4 2 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq0351 := sq_of_table hp 0 3 5 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq2476 := sq_of_table hp 2 4 7 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sq3765 := sq_of_table hp 3 7 6 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hSq _ _ _ _ sq0142 with ⟨h014, _, h420, _⟩ | ⟨h410, _, h024, _⟩
    · have hsq0351 : NextRay X t (p 0) (p 3) (p 5) ∧ NextRay X t (p 3) (p 5) (p 1) ∧
          NextRay X t (p 5) (p 1) (p 0) ∧ NextRay X t (p 1) (p 0) (p 3) := by
        rcases hSq _ _ _ _ sq0351 with h | ⟨_, _, h015, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h015 h014) (p.injective.ne (by decide))
      have hsq2476 : NextRay X t (p 2) (p 4) (p 7) ∧ NextRay X t (p 4) (p 7) (p 6) ∧
          NextRay X t (p 7) (p 6) (p 2) ∧ NextRay X t (p 6) (p 2) (p 4) := by
        rcases hSq _ _ _ _ sq2476 with h | ⟨_, h426, _, _⟩
        · exact h
        · exact absurd (next_succ_eq hU h426 h420) (p.injective.ne (by decide))
      rcases hSq _ _ _ _ sq3765 with ⟨_, h765, _, _⟩ | ⟨_, _, h356, _⟩
      · exact absurd (next_succ_eq hU h765 hsq2476.2.2.1) (p.injective.ne (by decide))
      · exact absurd (next_succ_eq hU h356 hsq0351.2.1) (p.injective.ne (by decide))
    · have hsq0351 : NextRay X t (p 5) (p 3) (p 0) ∧ NextRay X t (p 3) (p 0) (p 1) ∧
          NextRay X t (p 0) (p 1) (p 5) ∧ NextRay X t (p 1) (p 5) (p 3) := by
        rcases hSq _ _ _ _ sq0351 with ⟨_, _, h510, _⟩ | h
        · exact absurd (next_pred_eq hU h510 h410) (p.injective.ne (by decide))
        · exact h
      have hsq2476 : NextRay X t (p 7) (p 4) (p 2) ∧ NextRay X t (p 4) (p 2) (p 6) ∧
          NextRay X t (p 2) (p 6) (p 7) ∧ NextRay X t (p 6) (p 7) (p 4) := by
        rcases hSq _ _ _ _ sq2476 with ⟨_, _, _, h624⟩ | h
        · exact absurd (next_pred_eq hU h624 h024) (p.injective.ne (by decide))
        · exact h
      rcases hSq _ _ _ _ sq3765 with ⟨_, _, h653, _⟩ | ⟨_, _, _, h567⟩
      · exact absurd (next_pred_eq hU h653 hsq0351.2.2.2) (p.injective.ne (by decide))
      · exact absurd (next_pred_eq hU h567 hsq2476.2.2.1) (p.injective.ne (by decide))

end Sphere.Proofs
