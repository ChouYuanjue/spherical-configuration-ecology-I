/- Adapted from SphereWork/M538/TypeLM.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #820, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Shared lemmas refer to the local ring geometry. -/
import SphereWork.M549.Orbit

/-!
# M538：左端的 `C₂ᵥ` 与开区间内的 `C₂`

左端 `b = e, c = s`：四个坐标翻转都保持点集，完整群恰为 `C₂ᵥ`，轨道为下环四点与上环两对。
开区间 `a > b > e > h`：下环 `b` 对的高度唯一，迫使两个水平符号相同，完整群为 `C₂`。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

theorem fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

theorem turn_zero_eq (s : ℝ) : turn ((↑(0 : Fin 2).val : ℝ) * Real.pi) s 1 = diagFun 1 s := by
  funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]

theorem turn_one_eq (s : ℝ) :
    turn ((↑(1 : Fin 2).val : ℝ) * Real.pi) s 1 = diagFun (-1) (-s) := by
  funext p; ext k; fin_cases k <;> simp [turn, diagFun, xyz]

theorem diagO_exists {ε δ : ℝ} (he : Sign ε) (hd : Sign δ) : ∃ U : O, (U : E → E) = diagFun ε δ :=
  ⟨diagO he hd, rfl⟩

/-! ## 左端 -/

section left
variable {a b h c : ℝ}

def gL : Fin 4 → E → E := ![diagFun 1 1, diagFun 1 (-1), diagFun (-1) (-1), diagFun (-1) 1]
def pL : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![0, 7, 6, 5, 4, 3, 2, 1], ![4, 5, 6, 7, 0, 1, 2, 3],
    ![4, 3, 2, 1, 0, 7, 6, 5]]

theorem gL_act (k : Fin 4) (i : Fin 8) :
    gL k (ring8 a b h b c c i) = ring8 a b h b c c (pL k i) := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [gL, pL, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    diagFun_xyz]

theorem pL_inv (k : Fin 4) (i : Fin 8) : pL k (pL k i) = i := by
  revert k i; decide

theorem mem_C2v_iff (g : E → E) : g ∈ C2v ↔ ∃ k, g = gL k := by
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    rcases fin2_cases j with rfl | rfl <;> rcases hs with rfl | rfl
    · exact ⟨0, by rw [turn_zero_eq]; rfl⟩
    · exact ⟨1, by rw [turn_zero_eq]; rfl⟩
    · exact ⟨2, by rw [turn_one_eq]; rfl⟩
    · exact ⟨3, by rw [turn_one_eq, neg_neg]; rfl⟩
  · rintro ⟨k, rfl⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact ⟨0, 1, Or.inl rfl, by rw [turn_zero_eq]; rfl⟩
    · exact ⟨0, -1, Or.inr rfl, by rw [turn_zero_eq]; rfl⟩
    · exact ⟨1, 1, Or.inl rfl, by rw [turn_one_eq]; rfl⟩
    · exact ⟨1, -1, Or.inr rfl, by rw [turn_one_eq, neg_neg]; rfl⟩

theorem gL_iso (k : Fin 4) : ∃ U : O, (U : E → E) = gL k := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact diagO_exists (Or.inl rfl) (Or.inl rfl)
  · exact diagO_exists (Or.inl rfl) (Or.inr rfl)
  · exact diagO_exists (Or.inr rfl) (Or.inr rfl)
  · exact diagO_exists (Or.inr rfl) (Or.inl rfl)

theorem mem_full_left (hG : Good a b h b c c) (hha : h < a) (hba : b < a) (g : E → E) :
    g ∈ FullGroup (ring8 a b h b c c) ↔ ∃ k, g = gL k := by
  constructor
  · rintro ⟨⟨U, rfl⟩, hp⟩
    obtain ⟨σ, hσ⟩ := perm_of_preserves hG.injective U hp
    have h04 := pair_a hG hba hba hha (σ.injective.ne (by decide : (0 : Fin 8) ≠ 4))
      (by rw [tab_perm hG U σ hσ]; simp [tab])
    have h04' : (σ 0 = 0 ∧ σ 4 = 4) ∨ (σ 0 = 4 ∧ σ 4 = 0) := h04
    obtain ⟨ε1, ε2, hs1, hs2, hU⟩ := axis_diag hG hha.ne U σ hσ h04'
    rw [hU]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨gL_iso k, preserves_of_perm (gL k) (invPerm (pL k) (pL_inv k)) (gL_act k)⟩

theorem fullGroup_left (hG : Good a b h b c c) (hha : h < a) (hba : b < a) :
    FullGroup (ring8 a b h b c c) = C2v := by
  ext g; rw [mem_full_left hG hha hba, mem_C2v_iff]

theorem type_left (hG : Good a b h b c c) (hha : h < a) (hba : b < a) :
    HasType (ring8 a b h b c c) C2v [4, 2, 2] := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, fullGroup_left hG hha hba⟩, ?_⟩
  exact orbitSizes_of_table hG.injective gL pL (mem_full_left hG hha hba) gL_act [4, 2, 2]
    ![1, 0, 2] (by decide) (by decide)

end left

/-! ## 开区间 -/

section mid
variable {a b h e c s : ℝ}

def gM : Fin 2 → E → E := ![diagFun 1 1, diagFun (-1) (-1)]
def pM : Fin 2 → Fin 8 → Fin 8 := ![![0, 1, 2, 3, 4, 5, 6, 7], ![4, 5, 6, 7, 0, 1, 2, 3]]

theorem gM_act (k : Fin 2) (i : Fin 8) :
    gM k (ring8 a b h e c s i) = ring8 a b h e c s (pM k i) := by
  rcases fin2_cases k with rfl | rfl <;>
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [gM, pM, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    diagFun_xyz]

theorem pM_inv (k : Fin 2) (i : Fin 8) : pM k (pM k i) = i := by
  revert k i; decide

theorem mem_C2_iff (g : E → E) : g ∈ C2 ↔ ∃ k, g = gM k := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases fin2_cases j with rfl | rfl
    · exact ⟨0, by rw [turn_zero_eq]; rfl⟩
    · exact ⟨1, by rw [turn_one_eq]; rfl⟩
  · rintro ⟨k, rfl⟩
    rcases fin2_cases k with rfl | rfl
    · exact ⟨0, by rw [turn_zero_eq]; rfl⟩
    · exact ⟨1, by rw [turn_one_eq]; rfl⟩

theorem mem_full_mid (hG : Good a b h e c s) (hab : b < a) (hbe : e < b) (heh : h < e)
    (g : E → E) : g ∈ FullGroup (ring8 a b h e c s) ↔ ∃ k, g = gM k := by
  constructor
  · rintro ⟨⟨U, rfl⟩, hp⟩
    obtain ⟨σ, hσ⟩ := perm_of_preserves hG.injective U hp
    have hea : e < a := hbe.trans hab
    have hha : h < a := heh.trans hea
    have h04 := pair_a hG hab hea hha (σ.injective.ne (by decide : (0 : Fin 8) ≠ 4))
      (by rw [tab_perm hG U σ hσ]; simp [tab])
    have h04' : (σ 0 = 0 ∧ σ 4 = 4) ∨ (σ 0 = 4 ∧ σ 4 = 0) := h04
    obtain ⟨ε1, ε2, hs1, hs2, hU⟩ := axis_diag hG hha.ne U σ hσ h04'
    have pb := hG.pb; have pa := hG.pa; have ph := hG.ph
    -- `σ 1 ∈ {1, 5}`
    have h1 := hσ 1
    rw [hU, ring8_1, diagFun_xyz] at h1
    have hRb := hG.Rb; have hc := hG.pc; have hs := hG.ps
    have hRbc : R b * c ≠ 0 := (mul_pos hRb hc).ne'
    have hRbs : R b * s ≠ 0 := (mul_pos hRb hs).ne'
    have hk : (ε1 = 1 ∧ ε2 = 1) ∨ (ε1 = -1 ∧ ε2 = -1) := by
      rcases fin8_cases (σ 1) with e1 | e1 | e1 | e1 | e1 | e1 | e1 | e1 <;>
        rw [e1] at h1 <;>
        simp only [ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7]
          at h1 <;>
        have h1z := congrArg (fun p : E => p 2) h1 <;>
        have h1x := congrArg (fun p : E => p 0) h1 <;>
        have h1y := congrArg (fun p : E => p 1) h1 <;>
        simp only [xyz_apply0, xyz_apply1, xyz_apply2] at h1z h1x h1y
      · linarith
      · left
        constructor
        · exact (mul_left_eq_self₀.mp h1x).resolve_right hRbc
        · exact (mul_left_eq_self₀.mp h1y).resolve_right hRbs
      · linarith
      · linarith
      · linarith
      · right
        constructor
        · have : (ε1 + 1) * (R b * c) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_right hRbc; linarith
        · have : (ε2 + 1) * (R b * s) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_right hRbs; linarith
      · linarith
      · linarith
    rw [hU]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, preserves_of_perm (gM k) (invPerm (pM k) (pM_inv k)) (gM_act k)⟩
    rcases fin2_cases k with rfl | rfl
    · exact diagO_exists (Or.inl rfl) (Or.inl rfl)
    · exact diagO_exists (Or.inr rfl) (Or.inr rfl)

theorem type_mid (hG : Good a b h e c s) (hab : b < a) (hbe : e < b) (heh : h < e) :
    HasType (ring8 a b h e c s) C2 [2, 2, 2, 2] := by
  have hfull : FullGroup (ring8 a b h e c s) = C2 := by
    ext g; rw [mem_full_mid hG hab hbe heh, mem_C2_iff]
  refine ⟨⟨LinearIsometryEquiv.refl ℝ E, hfull⟩, ?_⟩
  exact orbitSizes_of_table hG.injective gM pM (mem_full_mid hG hab hbe heh) gM_act
    [2, 2, 2, 2] ![0, 1, 2, 3] (by decide) (by decide)

end mid

end Sphere.Proofs.M549Work
