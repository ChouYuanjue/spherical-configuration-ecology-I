import SphereWork.M541.B.TypeLM

/-!
# M541（B）：右端的 `D₂`

右端 `a = b, h = e`。完整群由恒等、主轴半转以及两个水平半转 `hturnFun c s`、
`hturnFun (-c) (-s)` 组成，后两者的轴分别在 `θ/2` 与 `θ/2 + π/2` 方向，互相垂直。
用半角旋转 `Q`（绕竖轴转 `-θ/2`）把这两根轴分别转到 `x` 轴与 `y` 轴，得到标准的 `D₂`。
轨道为两组四点。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

theorem hturnFun_xyz (c s x y z : ℝ) :
    hturnFun c s (xyz x y z) = xyz (c * x + s * y) (s * x - c * y) (-z) := rfl

theorem rotFun_xyz (c s x y z : ℝ) :
    rotFun c s (xyz x y z) = xyz (c * x - s * y) (s * x + c * y) z := rfl

section right
variable {a h c s : ℝ}

def gR (c s : ℝ) : Fin 4 → E → E :=
  ![diagFun 1 1, diagFun (-1) (-1), hturnFun c s, hturnFun (-c) (-s)]
def pR : Fin 4 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7], ![4, 5, 6, 7, 0, 1, 2, 3], ![1, 0, 7, 6, 5, 4, 3, 2],
    ![5, 4, 3, 2, 1, 0, 7, 6]]

theorem pR_inv (k : Fin 4) (i : Fin 8) : pR k (pR k i) = i := by
  revert k i; decide

theorem gR_act (hcs : c ^ 2 + s ^ 2 = 1) (k : Fin 4) (i : Fin 8) :
    gR c s k (ring8 a a h h c s i) = ring8 a a h h c s (pR k i) := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [gR, pR, ring8_0, ring8_1, ring8_2, ring8_3, ring8_4, ring8_5, ring8_6, ring8_7,
    diagFun_xyz, hturnFun_xyz] <;>
  refine xyz_ext ?_ ?_ ?_ <;>
  first
  | ring1
  | linear_combination R a * hcs
  | linear_combination (-R a) * hcs
  | linear_combination R h * hcs
  | linear_combination (-R h) * hcs

theorem gR_iso (hcs : c ^ 2 + s ^ 2 = 1) (k : Fin 4) : ∃ U : O, (U : E → E) = gR c s k := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact diagO_exists (Or.inl rfl) (Or.inl rfl)
  · exact diagO_exists (Or.inr rfl) (Or.inr rfl)
  · exact ⟨hturnO hcs, rfl⟩
  · exact ⟨hturnO (c := -c) (s := -s) (by linear_combination hcs), rfl⟩

theorem gR_preserves (hcs : c ^ 2 + s ^ 2 = 1) (k : Fin 4) :
    Preserves (ring8 a a h h c s) (gR c s k) :=
  preserves_of_perm (gR c s k) (invPerm (pR k) (pR_inv k)) (gR_act hcs k)

/-- 竖轴固定的情形。 -/
theorem caseA_right (hG : Good a a h h c s) (hha : h < a) (U : O) (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i, U (ring8 a a h h c s i) = ring8 a a h h c s (σ i))
    (h04 : (σ 0 = 0 ∧ σ 4 = 4) ∨ (σ 0 = 4 ∧ σ 4 = 0)) :
    (U : E → E) = diagFun 1 1 ∨ (U : E → E) = diagFun (-1) (-1) := by
  obtain ⟨ε1, ε2, hs1, hs2, hU⟩ := axis_diag hG hha.ne U σ hσ h04
  have pa := hG.pa; have ph := hG.ph
  have h1 := hσ 1
  rw [hU, ring8_1, diagFun_xyz] at h1
  have hRa := hG.Rb; have hc := hG.pc; have hs := hG.ps
  have hRbc : R a * c ≠ 0 := (mul_pos hRa hc).ne'
  have hRbs : R a * s ≠ 0 := (mul_pos hRa hs).ne'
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
      · have : (ε1 + 1) * (R a * c) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hRbc; linarith
      · have : (ε2 + 1) * (R a * s) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hRbs; linarith
    · linarith
    · linarith
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hU
  · exact Or.inr hU

theorem hturn_invol (hcs : c ^ 2 + s ^ 2 = 1) (p : E) : hturnFun c s (hturnFun c s p) = p := by
  rw [xyz_eta p, hturnFun_xyz, hturnFun_xyz]
  refine xyz_ext ?_ ?_ ?_
  · linear_combination p 0 * hcs
  · linear_combination p 1 * hcs
  · ring

theorem mem_full_right (hG : Good a a h h c s) (hha : h < a) (g : E → E) :
    g ∈ FullGroup (ring8 a a h h c s) ↔ ∃ k, g = gR c s k := by
  have hcs := hG.cs
  constructor
  · rintro ⟨⟨U, rfl⟩, hp⟩
    obtain ⟨σ, hσ⟩ := perm_of_preserves hG.injective U hp
    have hpair := pair_a_right hG rfl rfl hha (σ.injective.ne (by decide : (0 : Fin 8) ≠ 4))
      (by rw [tab_perm hG U σ hσ]; simp [tab])
    rcases hpair with h0 | h0 | h0 | h0
    · rcases caseA_right hG hha U σ hσ (Or.inl h0) with hU | hU
      · exact ⟨0, hU⟩
      · exact ⟨1, hU⟩
    · rcases caseA_right hG hha U σ hσ (Or.inr h0) with hU | hU
      · exact ⟨0, hU⟩
      · exact ⟨1, hU⟩
    all_goals
      set H : O := hturnO hcs with hHdef
      have hHc : (H : E → E) = hturnFun c s := rfl
      have hp' : Preserves (ring8 a a h h c s) ((U.trans H : O) : E → E) := by
        have : ((U.trans H : O) : E → E) = (H : E → E) ∘ U := rfl
        rw [this, hHc]
        exact preserves_comp (gR_preserves (k := 2) hcs) hp
      obtain ⟨σ', hσ'⟩ := perm_of_preserves hG.injective _ hp'
      have hval (i : Fin 8) : σ' i = pR 2 (σ i) := by
        apply hG.injective
        rw [← hσ', ← gR_act (k := 2) hcs, ← hσ]
        rfl
      have h04' : (σ' 0 = 0 ∧ σ' 4 = 4) ∨ (σ' 0 = 4 ∧ σ' 4 = 0) := by
        rw [hval, hval, h0.1, h0.2]
        decide
      have hUeq : (U : E → E) = hturnFun c s ∘ ((U.trans H : O) : E → E) := by
        funext p
        change U p = hturnFun c s (hturnFun c s (U p))
        rw [hturn_invol hcs]
      rcases caseA_right hG hha _ σ' hσ' h04' with hU' | hU'
      · refine ⟨2, ?_⟩
        rw [hUeq, hU']
        funext p
        show hturnFun c s (diagFun 1 1 p) = hturnFun c s p
        simp only [hturnFun, diagFun, xyz_apply0, xyz_apply1, xyz_apply2]
        refine xyz_ext ?_ ?_ ?_ <;> ring
      · refine ⟨3, ?_⟩
        rw [hUeq, hU']
        funext p
        show hturnFun c s (diagFun (-1) (-1) p) = hturnFun (-c) (-s) p
        simp only [hturnFun, diagFun, xyz_apply0, xyz_apply1, xyz_apply2]
        refine xyz_ext ?_ ?_ ?_ <;> ring
  · rintro ⟨k, rfl⟩
    exact ⟨gR_iso hcs k, gR_preserves hcs k⟩

/-! ## 半角旋转 -/

def gD : Fin 4 → E → E := ![diagFun 1 1, diagFun (-1) (-1), hturnFun 1 0, hturnFun (-1) 0]

theorem turn_zero_eq' (s : ℝ) : turn ((↑(0 : Fin 2).val : ℝ) * Real.pi) s s =
    fun p => xyz (p 0) (s * p 1) (s * p 2) := by
  funext p; ext k; fin_cases k <;> simp [turn, xyz]

theorem turn_one_eq' (s : ℝ) : turn ((↑(1 : Fin 2).val : ℝ) * Real.pi) s s =
    fun p => xyz (-p 0) (-(s * p 1)) (s * p 2) := by
  funext p; ext k; fin_cases k <;> simp [turn, xyz]

theorem mem_D2_iff (g : E → E) : g ∈ D2 ↔ ∃ k, g = gD k := by
  have e0 : gD 0 = fun p => xyz (p 0) (1 * p 1) (1 * p 2) := by
    funext p; ext k; fin_cases k <;> simp [gD, diagFun, xyz]
  have e1 : gD 1 = fun p => xyz (-p 0) (-(1 * p 1)) (1 * p 2) := by
    funext p; ext k; fin_cases k <;> simp [gD, diagFun, xyz]
  have e2 : gD 2 = fun p => xyz (p 0) (-1 * p 1) (-1 * p 2) := by
    funext p; ext k; fin_cases k <;> simp [gD, hturnFun, xyz]
  have e3 : gD 3 = fun p => xyz (-p 0) (-(-1 * p 1)) (-1 * p 2) := by
    funext p; ext k; fin_cases k <;> simp [gD, hturnFun, xyz]
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    rcases fin2_cases j with rfl | rfl <;> rcases hs with rfl | rfl
    · exact ⟨0, by rw [turn_zero_eq', e0]⟩
    · exact ⟨2, by rw [turn_zero_eq', e2]⟩
    · exact ⟨1, by rw [turn_one_eq', e1]⟩
    · exact ⟨3, by rw [turn_one_eq', e3]⟩
  · rintro ⟨k, rfl⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact ⟨0, 1, Or.inl rfl, by rw [turn_zero_eq', e0]⟩
    · exact ⟨1, 1, Or.inl rfl, by rw [turn_one_eq', e1]⟩
    · exact ⟨0, -1, Or.inr rfl, by rw [turn_zero_eq', e2]⟩
    · exact ⟨1, -1, Or.inr rfl, by rw [turn_one_eq', e3]⟩

theorem gD_iso (k : Fin 4) : ∃ U : O, (U : E → E) = gD k := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact diagO_exists (Or.inl rfl) (Or.inl rfl)
  · exact diagO_exists (Or.inr rfl) (Or.inr rfl)
  · exact ⟨hturnO (c := 1) (s := 0) (by norm_num), rfl⟩
  · exact ⟨hturnO (c := -1) (s := 0) (by norm_num), rfl⟩

/-- 半角：`γ² - σ² = c, 2γσ = s, γ² + σ² = 1`。 -/
theorem half_angle (hc : 0 < c) (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ γ σ : ℝ, γ ^ 2 + σ ^ 2 = 1 ∧ γ ^ 2 - σ ^ 2 = c ∧ 2 * γ * σ = s := by
  have hc1 : c < 1 := by nlinarith
  refine ⟨Real.sqrt ((1 + c) / 2), Real.sqrt ((1 - c) / 2), ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  · have h1 : 0 ≤ 2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) := by positivity
    have h2 : (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2)) ^ 2 = s ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      linear_combination -hcs
    nlinarith [sq_nonneg (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) - s),
      sq_nonneg (2 * Real.sqrt ((1 + c) / 2) * Real.sqrt ((1 - c) / 2) + s)]

theorem type_right (hG : Good a a h h c s) (hha : h < a) :
    HasType (ring8 a a h h c s) D2 [4, 4] := by
  have hcs := hG.cs
  obtain ⟨γ, σ, h1, h2, h3⟩ := half_angle hG.pc hG.ps hcs
  have hQ : γ ^ 2 + (-σ) ^ 2 = 1 := by linear_combination h1
  set Q : O := rotO hQ with hQdef
  set Q' : O := rotO h1 with hQ'def
  have hQc : (Q : E → E) = rotFun γ (-σ) := rfl
  have hQ'c : (Q' : E → E) = rotFun γ σ := rfl
  have hQQ' (p : E) : Q (Q' p) = p := by
    rw [hQc, hQ'c]
    rw [xyz_eta p, rotFun_xyz, rotFun_xyz]
    refine xyz_ext ?_ ?_ rfl
    · linear_combination p 0 * h1
    · linear_combination p 1 * h1
  have hQ'Q (p : E) : Q' (Q p) = p := by
    rw [hQc, hQ'c]
    rw [xyz_eta p, rotFun_xyz, rotFun_xyz]
    refine xyz_ext ?_ ?_ rfl
    · linear_combination p 0 * h1
    · linear_combination p 1 * h1
  -- 交换关系 `gD k ∘ Q = Q ∘ gR k`
  have hcomm (k : Fin 4) (p : E) : gD k (Q p) = Q (gR c s k p) := by
    rw [hQc, xyz_eta p]
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · show diagFun 1 1 (rotFun γ (-σ) (xyz (p 0) (p 1) (p 2))) =
        rotFun γ (-σ) (diagFun 1 1 (xyz (p 0) (p 1) (p 2)))
      rw [rotFun_xyz, diagFun_xyz, diagFun_xyz, rotFun_xyz]
      refine xyz_ext ?_ ?_ ?_ <;> ring
    · show diagFun (-1) (-1) (rotFun γ (-σ) (xyz (p 0) (p 1) (p 2))) =
        rotFun γ (-σ) (diagFun (-1) (-1) (xyz (p 0) (p 1) (p 2)))
      rw [rotFun_xyz, diagFun_xyz, diagFun_xyz, rotFun_xyz]
      refine xyz_ext ?_ ?_ ?_ <;> ring
    · show hturnFun 1 0 (rotFun γ (-σ) (xyz (p 0) (p 1) (p 2))) =
        rotFun γ (-σ) (hturnFun c s (xyz (p 0) (p 1) (p 2)))
      rw [rotFun_xyz, hturnFun_xyz, hturnFun_xyz, rotFun_xyz, ← h2, ← h3]
      refine xyz_ext ?_ ?_ rfl
      · linear_combination (-(γ * p 0 + σ * p 1)) * h1
      · linear_combination (-(σ * p 0 - γ * p 1)) * h1
    · show hturnFun (-1) 0 (rotFun γ (-σ) (xyz (p 0) (p 1) (p 2))) =
        rotFun γ (-σ) (hturnFun (-c) (-s) (xyz (p 0) (p 1) (p 2)))
      rw [rotFun_xyz, hturnFun_xyz, hturnFun_xyz, rotFun_xyz, ← h2, ← h3]
      refine xyz_ext ?_ ?_ rfl
      · linear_combination (γ * p 0 + σ * p 1) * h1
      · linear_combination (σ * p 0 - γ * p 1) * h1
  have hfull : FullGroup (fun i => Q (ring8 a a h h c s i)) = D2 := by
    ext g
    rw [mem_D2_iff]
    constructor
    · rintro ⟨⟨U, rfl⟩, hp⟩
      have hV : Preserves (ring8 a a h h c s) ((Q.trans (U.trans Q') : O) : E → E) := by
        have hr : Set.range (fun i => Q (ring8 a a h h c s i)) =
            Q '' Set.range (ring8 a a h h c s) := Set.range_comp Q _
        unfold Preserves at hp ⊢
        have : ((Q.trans (U.trans Q') : O) : E → E) = Q' ∘ U ∘ Q := rfl
        rw [this, Set.image_comp, Set.image_comp, ← hr, hp, hr, ← Set.image_comp]
        have : (Q' : E → E) ∘ Q = id := funext hQ'Q
        rw [this, Set.image_id]
      obtain ⟨k, hk⟩ := (mem_full_right hG hha _).mp ⟨⟨_, rfl⟩, hV⟩
      refine ⟨k, ?_⟩
      funext p
      have e1 : U p = Q (Q' (U (Q (Q' p)))) := by rw [hQQ', hQQ']
      rw [e1]
      have e2 : Q' (U (Q (Q' p))) = gR c s k (Q' p) := by
        rw [← hk]; rfl
      rw [e2, ← hcomm, hQQ']
    · rintro ⟨k, rfl⟩
      refine ⟨gD_iso k, ?_⟩
      apply preserves_of_perm (gD k) (invPerm (pR k) (pR_inv k))
      intro i
      rw [hcomm, gR_act hcs]
      rfl
  refine ⟨⟨Q, hfull⟩, ?_⟩
  exact orbitSizes_of_table hG.injective (gR c s) pR (mem_full_right hG hha) (gR_act hcs)
    [4, 4] ![0, 2] (by decide) (by decide)

end right

end Sphere.Work.M541.B
