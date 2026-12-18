/- Adapted from SphereWork/M538/Axis.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #820, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Shared lemmas refer to the local ring geometry. -/
import SphereWork.M549.GroupBase

/-!
# M538：竖轴的识别

在 `Good` 下二十八条边的内积分成互不相交的几段：同环边 `ah, be` 为正，正号跨环边大于 `-0.3`，
负号跨环边小于 `-0.65`，四条对径边的内积 `2t² - 1`（`t = a, b, h, e`）落在 `(-0.62, -1/3)` 内。
所以 `2a² - 1` 不是全部内积的最大值，只是对径边中的最大者：`a` 严格大于 `b, h, e` 时只有
`{0, 4}` 取到它（`pair_a`），右端 `a = b, h = e` 时只有 `{0, 4}, {1, 5}` 取到它（`pair_a_right`）。
保持点集的正交变换保持内积表，故把 `{0, 4}` 映成自己（右端也可能映成 `{1, 5}`），
从而固定或翻转竖轴。竖轴固定时按高度确定 `σ 2`，得到 `U = diag(±1, ±1, 1)`。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

variable {a b h e c s : ℝ}

theorem ring8_height (k : Fin 8) :
    ring8 a b h e c s k 2 = (![a, -b, h, -e, a, -b, h, -e] : Fin 8 → ℝ) k := by
  rcases fin8_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- 只有 `{0, 4}` 的内积等于 `2a² - 1`（`a` 最高时）。 -/
theorem pair_a (hG : Good a b h e c s) (hb : b < a) (he : e < a) (hh : h < a) {i j : Fin 8}
    (hij : i ≠ j) (hv : tab a b h e c s i j = 2 * a ^ 2 - 1) :
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have ua := hG.ua; have la := hG.la
  have hb2 : b ^ 2 < a ^ 2 := by nlinarith
  have he2 : e ^ 2 < a ^ 2 := by nlinarith
  have hh2 : h ^ 2 < a ^ 2 := by nlinarith
  have hah : 0 < a * h := mul_pos pa ph
  have hbe : 0 < b * e := mul_pos pb pe
  have q1 := hG.q1; have q2 := hG.q2; have q3 := hG.q3; have q4 := hG.q4
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hij
  | (left; exact ⟨rfl, rfl⟩)
  | (right; exact ⟨rfl, rfl⟩)
  | (simp only [tab] at hv; simp at hv; linarith)

/-- 右端（`a = b, h = e`）：只有 `{0, 4}, {1, 5}` 的内积等于 `2a² - 1`。 -/
theorem pair_a_right (hG : Good a b h e c s) (hab : a = b) (hhe : h = e) (hh : h < a)
    {i j : Fin 8} (hij : i ≠ j) (hv : tab a b h e c s i j = 2 * a ^ 2 - 1) :
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  subst hab hhe
  have pa := hG.pa; have ph := hG.ph
  have ua := hG.ua; have la := hG.la
  have hh2 : h ^ 2 < a ^ 2 := by nlinarith
  have hah : 0 < a * h := mul_pos pa ph
  have q1 := hG.q1; have q2 := hG.q2; have q3 := hG.q3; have q4 := hG.q4
  have m1 := hG.m1; have m2 := hG.m2; have m3 := hG.m3; have m4 := hG.m4
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hij
  | (left; exact ⟨rfl, rfl⟩)
  | (right; left; exact ⟨rfl, rfl⟩)
  | (right; right; left; exact ⟨rfl, rfl⟩)
  | (right; right; right; exact ⟨rfl, rfl⟩)
  | (simp only [tab] at hv; simp at hv; linarith)

/-- 置换保持内积表。 -/
theorem tab_perm (hG : Good a b h e c s) (U : O) (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i, U (ring8 a b h e c s i) = ring8 a b h e c s (σ i)) (i j : Fin 8) :
    tab a b h e c s (σ i) (σ j) = tab a b h e c s i j := by
  rw [← hG.ip, ← hG.ip, ← hσ, ← hσ, U.inner_map_map]

theorem sum04 : ring8 a b h e c s 0 + ring8 a b h e c s 4 = (2 * a) • xyz 0 0 1 := by
  rw [ring8_0, ring8_4]; ext k; fin_cases k <;> simp [xyz]; ring

theorem sum15 : ring8 a b h e c s 1 + ring8 a b h e c s 5 = (-(2 * b)) • xyz 0 0 1 := by
  rw [ring8_1, ring8_5]; ext k; fin_cases k <;> simp [xyz]; ring

theorem U_e3_of {U : O} {t : ℝ} (ht : t ≠ 0) {v : E} (hv : U (t • xyz 0 0 1) = t • v) :
    U (xyz 0 0 1) = v := by
  rw [map_smul] at hv
  exact smul_right_injective E ht hv

theorem U_e1_of {U : O} (h3 : U (xyz 0 0 1) = xyz 0 0 1) {r z ε : ℝ} (hr : r ≠ 0)
    (hX : U (xyz r 0 z) = xyz (ε * r) 0 z) : U (xyz 1 0 0) = xyz ε 0 0 := by
  have hdec : xyz r 0 z = r • xyz 1 0 0 + z • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  rw [hdec, map_add, map_smul, map_smul, h3] at hX
  have : r • U (xyz 1 0 0) = r • xyz ε 0 0 := by
    have h2 : xyz (ε * r) 0 z = r • xyz ε 0 0 + z • xyz 0 0 1 := by
      ext k; fin_cases k <;> simp [xyz]; ring
    rw [h2] at hX
    exact add_right_cancel hX
  exact smul_right_injective E hr this

theorem U_e2_of {U : O} (h3 : U (xyz 0 0 1) = xyz 0 0 1) {r z ε : ℝ} (hr : r ≠ 0)
    (hX : U (xyz 0 r z) = xyz 0 (ε * r) z) : U (xyz 0 1 0) = xyz 0 ε 0 := by
  have hdec : xyz 0 r z = r • xyz 0 1 0 + z • xyz 0 0 1 := by
    ext k; fin_cases k <;> simp [xyz]
  rw [hdec, map_add, map_smul, map_smul, h3] at hX
  have : r • U (xyz 0 1 0) = r • xyz 0 ε 0 := by
    have h2 : xyz 0 (ε * r) z = r • xyz 0 ε 0 + z • xyz 0 0 1 := by
      ext k; fin_cases k <;> simp [xyz]; ring
    rw [h2] at hX
    exact add_right_cancel hX
  exact smul_right_injective E hr this

/-- 竖轴固定：`U` 是坐标翻转。 -/
theorem axis_diag (hG : Good a b h e c s) (hha : h ≠ a) (U : O) (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i, U (ring8 a b h e c s i) = ring8 a b h e c s (σ i))
    (h04 : (σ 0 = 0 ∧ σ 4 = 4) ∨ (σ 0 = 4 ∧ σ 4 = 0)) :
    ∃ ε1 ε2 : ℝ, Sign ε1 ∧ Sign ε2 ∧ (U : E → E) = diagFun ε1 ε2 := by
  have pa := hG.pa; have pb := hG.pb; have ph := hG.ph; have pe := hG.pe
  have h3 : U (xyz 0 0 1) = xyz 0 0 1 := by
    apply U_e3_of (t := 2 * a) (by positivity)
    rw [← sum04, map_add, hσ, hσ]
    rcases h04 with ⟨e0, e4⟩ | ⟨e0, e4⟩ <;> rw [e0, e4]
    exact add_comm _ _
  have hσ2 : σ 2 = 2 ∨ σ 2 = 6 := by
    have hh := height_map U h3 (ring8 a b h e c s 2)
    rw [hσ, ring8_height, ring8_height] at hh
    rcases fin8_cases (σ 2) with e | e | e | e | e | e | e | e <;> rw [e] at hh ⊢ <;>
      simp at hh ⊢ <;> first | exact absurd hh.symm hha | linarith
  have hRa := hG.Ra; have hRh := hG.Rh
  obtain ⟨ε1, hs1, h1⟩ : ∃ ε1 : ℝ, Sign ε1 ∧ U (xyz 1 0 0) = xyz ε1 0 0 := by
    rcases h04 with ⟨e0, -⟩ | ⟨e0, -⟩
    · refine ⟨1, Or.inl rfl, U_e1_of h3 hRa.ne' (z := a) ?_⟩
      have := hσ 0; rw [e0, ring8_0] at this; rw [this, one_mul]
    · refine ⟨-1, Or.inr rfl, U_e1_of h3 hRa.ne' (z := a) ?_⟩
      have := hσ 0; rw [e0, ring8_0, ring8_4] at this; rw [this, neg_one_mul]
  obtain ⟨ε2, hs2, h2⟩ : ∃ ε2 : ℝ, Sign ε2 ∧ U (xyz 0 1 0) = xyz 0 ε2 0 := by
    rcases hσ2 with e2 | e2
    · refine ⟨1, Or.inl rfl, U_e2_of h3 hRh.ne' (z := h) ?_⟩
      have := hσ 2; rw [e2, ring8_2] at this; rw [this, one_mul]
    · refine ⟨-1, Or.inr rfl, U_e2_of h3 hRh.ne' (z := h) ?_⟩
      have := hσ 2; rw [e2, ring8_2, ring8_6] at this; rw [this, neg_one_mul]
  exact ⟨ε1, ε2, hs1, hs2, eq_diag U ε1 ε2 h3 h1 h2⟩

end Sphere.Proofs.M549Work
