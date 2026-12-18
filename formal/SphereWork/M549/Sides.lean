/- Adapted from SphereWork/M537/Sides.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Param

/-!
# M537：倾斜路径两端与中点

`Y = tilt P φ` 关于竖轴半转对称时，沿 `Z(α) = rotOdd κ α Y` 的两端分别是 `P` 与
`hz ∘ P ∘ (+4)`，后者与 `P` 全等。跨环边沿路径是 `A cos α + B sin α + C`，`|A| ≤ 1`，
故中点值不超过两端平均加 `φ²/2`；能量二阶导数为 `Ψ`，故中点能量不超过两端平均减 `m φ²/2`。
下环坐标给出 `Y` 的 `ring8` 形式。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 竖轴半转 -/

theorem hz_xyz (x y z : ℝ) : hz (xyz x y z) = xyz (-x) (-y) z := by
  unfold hz
  rw [xyz_apply0, xyz_apply1, xyz_apply2]

theorem hz_hz (x : E) : hz (hz x) = x := by
  unfold hz
  rw [xyz_apply0, xyz_apply1, xyz_apply2, neg_neg, neg_neg, ← xyz_eta]

theorem inner_hz (x y : E) : ⟪hz x, hz y⟫ = ⟪x, y⟫ := by
  unfold hz
  rw [inner_xyz, ip]
  ring

theorem hz_cs : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num

/-- 竖轴半转作为正交变换。 -/
def hzO : O := rotO hz_cs

theorem hzO_apply (x : E) : hzO x = hz x := by
  show rotFun (-1) 0 x = hz x
  unfold rotFun hz
  exact xyz_ext (by ring) (by ring) rfl

theorem ring8_hz (a b h e c s : ℝ) (i : Fin 8) :
    ring8 a b h e c s (i + 4) = hz (ring8 a b h e c s i) := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ring8, hz_xyz]

theorem add44 (i : Fin 8) : i + 4 + 4 = i := by revert i; decide

theorem par1 (j : Fin 8) : (j + 1).val % 2 ≠ j.val % 2 := by revert j; decide

theorem rotOdd_zero (k1 k2 : ℝ) (W : Points 8) : rotOdd k1 k2 0 W = W := by
  funext j
  unfold rotOdd
  split_ifs
  · rfl
  · exact rotH_zero _

section ends
variable {k1 k2 φ : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) {P : Points 8}
include hk

theorem rotOdd_back : rotOdd k1 k2 (-φ) (rotOdd k1 k2 φ P) = P := by
  funext j
  rcases parity j with h | h
  · rw [rotOdd_even _ h, rotOdd_even _ h]
  · rw [rotOdd_odd _ h, rotOdd_odd _ h, rotH_inv hk]

theorem rotH_hz_rotH (x : E) : rotH k1 k2 φ (hz (rotH k1 k2 φ x)) = hz x := by
  have h := hz_rotH_hz (k1 := k1) (k2 := k2) φ (rotH k1 k2 φ x)
  rw [rotH_inv hk] at h
  have h' := congrArg hz h
  rwa [hz_hz] at h'

/-- 对称中点向前转到端点得 `hz ∘ P ∘ (+4)`。 -/
theorem rotOdd_fwd (hY : ∀ i, rotOdd k1 k2 φ P (i + 4) = hz (rotOdd k1 k2 φ P i)) (i : Fin 8) :
    rotOdd k1 k2 φ (rotOdd k1 k2 φ P) i = hz (P (i + 4)) := by
  rcases parity i with h | h
  · have h4 : (i + 4).val % 2 = 0 := by rw [par4]; exact h
    rw [rotOdd_even _ h]
    have e := hY i
    rw [rotOdd_even _ h4] at e
    rw [e, hz_hz]
  · have h4 : (i + 4).val % 2 = 1 := by rw [par4]; exact h
    rw [rotOdd_odd _ h]
    have e := hY (i + 4)
    rw [add44, rotOdd_odd _ h4] at e
    rw [e, rotH_hz_rotH hk]

end ends

/-! ## 跨环边的中点估计 -/

theorem norm_kx_le {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) (x : E) : ‖kx k1 k2 x‖ ≤ ‖x‖ := by
  have h := inner_kx_kx2 hk x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [sq_nonneg ⟪kv k1 k2, x⟫, norm_nonneg (kx k1 k2 x), norm_nonneg x]

theorem cedge_mid {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) {p y : E} (hp : ‖p‖ = 1)
    (hy : ‖y‖ = 1) (φ : ℝ) :
    ⟪p, y⟫ ≤ (⟪p, rotH k1 k2 (-φ) y⟫ + ⟪p, rotH k1 k2 φ y⟫) / 2 + φ ^ 2 / 2 := by
  rw [inner_rotH, inner_rotH, Real.cos_neg, Real.sin_neg]
  have hA : ⟪kx k1 k2 p, kx k1 k2 y⟫ ≤ 1 := by
    calc ⟪kx k1 k2 p, kx k1 k2 y⟫ ≤ ‖kx k1 k2 p‖ * ‖kx k1 k2 y‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact (norm_kx_le hk p).trans hp.le
          · exact (norm_kx_le hk y).trans hy.le
      _ = 1 := by ring
  rw [inner_kx_kx2 hk] at hA
  have hc : 1 - φ ^ 2 / 2 ≤ Real.cos φ := Real.one_sub_sq_div_two_le_cos
  have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hc1)]

theorem pair_mid {k1 k2 : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) {W : Points 8} (hW : ∀ j, ‖W j‖ = 1)
    (j : Fin 8) (φ : ℝ) :
    ⟪W j, W (j + 1)⟫ ≤ (⟪rotOdd k1 k2 (-φ) W j, rotOdd k1 k2 (-φ) W (j + 1)⟫ +
      ⟪rotOdd k1 k2 φ W j, rotOdd k1 k2 φ W (j + 1)⟫) / 2 + φ ^ 2 / 2 := by
  have hp := par1 j
  rcases parity j with h | h
  · have h1 : (j + 1).val % 2 = 1 := by omega
    rw [rotOdd_even _ h, rotOdd_even _ h, rotOdd_odd _ h1, rotOdd_odd _ h1]
    exact cedge_mid hk (hW j) (hW (j + 1)) φ
  · have h1 : (j + 1).val % 2 = 0 := by omega
    rw [rotOdd_odd _ h, rotOdd_odd _ h, rotOdd_even _ h1, rotOdd_even _ h1,
      real_inner_comm (W (j + 1)) (W j), real_inner_comm (W (j + 1)) (rotH k1 k2 (-φ) (W j)),
      real_inner_comm (W (j + 1)) (rotH k1 k2 φ (W j))]
    exact cedge_mid hk (hW (j + 1)) (hW j) φ

/-! ## 能量的中点估计 -/

section mid
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
include hf

theorem energy_mid {k1 k2 φ m : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) (hφ : 0 ≤ φ) {Y : Points 8}
    (hlt : ∀ α ∈ Set.Icc (-φ) φ, ∀ i j, i < j →
      ⟪rotOdd k1 k2 α Y i, rotOdd k1 k2 α Y j⟫ < 1)
    (hm : ∀ α ∈ Set.Icc (-φ) φ, m ≤ Psi f k1 k2 (rotOdd k1 k2 α Y)) :
    Energy (dot f) Y ≤ (Energy (dot f) (rotOdd k1 k2 (-φ) Y) +
      Energy (dot f) (rotOdd k1 k2 φ Y)) / 2 - m * φ ^ 2 / 2 := by
  have h1 := fun α (hα : α ∈ Set.Icc (-φ) φ) => hasDerivAt_energy_rot hf hk Y α (hlt α hα)
  have h2 := fun α (hα : α ∈ Set.Icc (-φ) φ) => hasDerivAt_Psi1_rot hf hk Y α (hlt α hα)
  have := mid_bound hφ h1 h2 hm
  simpa only [rotOdd_zero] using this

end mid

/-! ## 倾斜后的 `ring8` 形式 -/

theorem ring8_of_coords {M t a : ℝ} {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1)
    (hA : ∀ i, ⟪Y i, Y (i + 2)⟫ = M) (hsum : Y 1 + Y 5 = xyz 0 0 (-t)) (ht : 0 < t)
    (hinj : Y 3 ≠ Y 7) (hb1 : t / 2 < 1) (hpos : 0 < Y 1 0 * Y 3 1 - Y 1 1 * Y 3 0)
    (h0 : Y 0 = xyz (R a) 0 a) (h4 : Y 4 = xyz (-R a) 0 a)
    (h2 : Y 2 = xyz 0 (R (M / a)) (M / a)) (h6 : Y 6 = xyz 0 (-R (M / a)) (M / a)) :
    Y = ring8 a (t / 2) (M / a) (M / (t / 2)) (Y 1 0 / R (t / 2)) (Y 1 1 / R (t / 2)) := by
  obtain ⟨e50, e51, e12, e52, e32, e72, e30, e31, e70, e71⟩ :=
    odd_coords hY hA hsum ht hinj hb1 hpos
  have hRb : 0 < R (t / 2) := R_pos (by nlinarith)
  funext j
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0]; rfl
  · conv_lhs => rw [xyz_eta (Y 1)]
    rw [ring8_1]
    exact xyz_ext (by field_simp) (by field_simp) e12
  · rw [h2]; rfl
  · conv_lhs => rw [xyz_eta (Y 3)]
    rw [ring8_3]
    refine xyz_ext ?_ ?_ e32
    · rw [e30]; field_simp
    · rw [e31]; field_simp
  · rw [h4]; rfl
  · conv_lhs => rw [xyz_eta (Y 5)]
    rw [ring8_5]
    refine xyz_ext ?_ ?_ e52
    · rw [e50]; field_simp
    · rw [e51]; field_simp
  · rw [h6]; rfl
  · conv_lhs => rw [xyz_eta (Y 7)]
    rw [ring8_7]
    refine xyz_ext ?_ ?_ e72
    · rw [e70]; field_simp
    · rw [e71]; field_simp

theorem cs_of_unit {b x y : ℝ} (hb : b ^ 2 < 1) (h : x ^ 2 + y ^ 2 + (-b) ^ 2 = 1) :
    (x / R b) ^ 2 + (y / R b) ^ 2 = 1 := by
  have hR := R_pos hb
  have hR2 := R_sq hb.le
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hR2]
  linarith

end Sphere.Proofs.M549Work
