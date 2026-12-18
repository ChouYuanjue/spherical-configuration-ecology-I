import SphereWork.M545.Coerc3

/-!
# M545：构型与其半转像之间的弧

记 `Z'_i = τ(Z_{i+4})`，`p = (Z + Z')/2`、`d = (Z - Z')/2`。对单位点组，`p ⊥ d`、
`‖p‖² + ‖d‖² = 1`。取 `m = p/‖p‖`、`n = d/‖d‖`、`θ = arcsin ‖d‖`，则大圆弧
`γ_i(s) = cos(sθ_i) m_i + sin(sθ_i) n_i` 在 `s = 1` 处为 `Z_i`，在 `s = -1` 处为 `Z'_i`。
`m` 关于半转对称，`θ n` 为奇；若 `Z_4 = τ Z_0` 则 `θ_0 n_0 = 0`。`θ_i ≤ 2‖d_i‖`，
`‖m_i - Z_i‖ ≤ 2‖d_i‖`，且对任何对称点组 `W` 有 `‖d_i‖ ≤ dist Z W`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

section arcdata
variable (Z : Points 8)

def Zp : Points 8 := fun i => tau (Z (i + 4))
def pp : Points 8 := fun i => (1 / 2 : ℝ) • (Z i + Zp Z i)
def dd : Points 8 := fun i => (1 / 2 : ℝ) • (Z i - Zp Z i)
def mm : Points 8 := fun i => ‖pp Z i‖⁻¹ • pp Z i
def nn : Points 8 := fun i => ‖dd Z i‖⁻¹ • dd Z i
def th (i : Fin 8) : ℝ := Real.arcsin ‖dd Z i‖

theorem fin_add_four_four (i : Fin 8) : i + 4 + 4 = i := by
  rw [add_assoc]; exact add_zero i

theorem Zp_four (i : Fin 8) : Zp Z (i + 4) = tau (Z i) := by
  unfold Zp; rw [fin_add_four_four]

theorem pp_four (i : Fin 8) : pp Z (i + 4) = tau (pp Z i) := by
  unfold pp; rw [Zp_four, tau_smul, tau_add]; unfold Zp; rw [tau_tau, add_comm]

theorem dd_four (i : Fin 8) : dd Z (i + 4) = -tau (dd Z i) := by
  unfold dd; rw [Zp_four, tau_smul, tau_sub]; unfold Zp; rw [tau_tau, ← smul_neg, neg_sub]

theorem mm_four (i : Fin 8) : mm Z (i + 4) = tau (mm Z i) := by
  unfold mm; rw [pp_four, norm_tau, tau_smul]

theorem nn_four (i : Fin 8) : nn Z (i + 4) = -tau (nn Z i) := by
  unfold nn; rw [dd_four, norm_neg, norm_tau, tau_smul, smul_neg]

theorem th_four (i : Fin 8) : th Z (i + 4) = th Z i := by
  unfold th; rw [dd_four, norm_neg, norm_tau]

variable {Z} (hZ : ∀ i, ‖Z i‖ = 1)
include hZ

theorem Zp_norm (i : Fin 8) : ‖Zp Z i‖ = 1 := by unfold Zp; rw [norm_tau, hZ]

theorem pp_dd_inner (i : Fin 8) : ⟪pp Z i, dd Z i⟫ = 0 := by
  unfold pp dd
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hZ,
    Zp_norm hZ, real_inner_comm (Zp Z i) (Z i)]
  ring

theorem pp_dd_sq (i : Fin 8) : ‖pp Z i‖ ^ 2 + ‖dd Z i‖ ^ 2 = 1 := by
  unfold pp dd
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num),
    norm_add_sq_real, norm_sub_sq_real, hZ, Zp_norm hZ]
  ring

theorem dd_le_one (i : Fin 8) : ‖dd Z i‖ ≤ 1 := by
  have := pp_dd_sq hZ i
  nlinarith [norm_nonneg (pp Z i), norm_nonneg (dd Z i)]

theorem pp_norm_eq (i : Fin 8) : ‖pp Z i‖ = Real.sqrt (1 - ‖dd Z i‖ ^ 2) := by
  rw [← pp_dd_sq hZ i, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]

theorem cos_th (i : Fin 8) : Real.cos (th Z i) = ‖pp Z i‖ := by
  unfold th; rw [Real.cos_arcsin, pp_norm_eq hZ]

theorem sin_th (i : Fin 8) : Real.sin (th Z i) = ‖dd Z i‖ := by
  unfold th
  exact Real.sin_arcsin (by linarith [norm_nonneg (dd Z i)]) (dd_le_one hZ i)

omit hZ in
theorem smul_inv_norm (x : E) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  by_cases h : x = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

omit hZ in
theorem pp_add_dd (i : Fin 8) : pp Z i + dd Z i = Z i := by
  unfold pp dd; rw [← smul_add]; ext k; simp; ring

omit hZ in
theorem pp_sub_dd (i : Fin 8) : pp Z i - dd Z i = Zp Z i := by
  unfold pp dd; rw [← smul_sub]; ext k; simp; ring

theorem arc_one (i : Fin 8) : arc (mm Z i) (nn Z i) (th Z i) 1 = Z i := by
  unfold arc mm nn
  rw [one_mul, cos_th hZ, sin_th hZ, smul_inv_norm, smul_inv_norm, pp_add_dd]

theorem arc_neg_one (i : Fin 8) : arc (mm Z i) (nn Z i) (th Z i) (-1) = Zp Z i := by
  unfold arc mm nn
  rw [neg_one_mul, Real.cos_neg, Real.sin_neg, cos_th hZ, sin_th hZ, smul_inv_norm, neg_smul,
    smul_inv_norm, ← sub_eq_add_neg, pp_sub_dd]

omit hZ in
theorem nn_norm_le (i : Fin 8) : ‖nn Z i‖ ≤ 1 := by
  unfold nn
  by_cases h : dd Z i = 0
  · simp [h]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem mm_nn_inner (i : Fin 8) : ⟪mm Z i, nn Z i⟫ = 0 := by
  unfold mm nn
  rw [real_inner_smul_left, real_inner_smul_right, pp_dd_inner hZ]; ring

theorem mm_norm (i : Fin 8) (hd : ‖dd Z i‖ < 1) : ‖mm Z i‖ = 1 := by
  have hp : pp Z i ≠ 0 := by
    intro h
    have := pp_dd_sq hZ i
    rw [h, norm_zero] at this
    nlinarith [norm_nonneg (dd Z i)]
  unfold mm
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

omit hZ in
theorem th_nonneg (i : Fin 8) : 0 ≤ th Z i := Real.arcsin_nonneg.mpr (norm_nonneg _)

theorem th_le (i : Fin 8) : th Z i ≤ 2 * ‖dd Z i‖ := by
  have h0 := th_nonneg (Z := Z) i
  have h1 : th Z i ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have h2 := Real.mul_le_sin h0 h1
  rw [sin_th hZ] at h2
  have hpi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have : th Z i ≤ Real.pi / 2 * ‖dd Z i‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left h2 hpi.le
    field_simp at this
    linarith
  nlinarith [norm_nonneg (dd Z i)]

omit hZ in
theorem w_norm_sq (i : Fin 8) : ‖th Z i • nn Z i‖ ^ 2 = th Z i ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases h : dd Z i = 0
  · have : th Z i = 0 := by unfold th; rw [h, norm_zero, Real.arcsin_zero]
    rw [this]; ring
  · unfold nn
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_pow,
      mul_one]

theorem mm_sub_le (i : Fin 8) (hd : ‖dd Z i‖ < 1) : ‖mm Z i - Z i‖ ≤ 2 * ‖dd Z i‖ := by
  have hpn : ‖pp Z i‖ ≤ 1 := by
    have := pp_dd_sq hZ i; nlinarith [norm_nonneg (pp Z i), norm_nonneg (dd Z i)]
  have e : mm Z i - Z i = (1 - ‖pp Z i‖) • mm Z i - dd Z i := by
    have h1 : pp Z i = ‖pp Z i‖ • mm Z i := by unfold mm; rw [smul_inv_norm]
    have h3 : Z i = ‖pp Z i‖ • mm Z i + dd Z i := by rw [← h1, pp_add_dd]
    rw [h3, sub_smul, one_smul]; abel
  rw [e]
  have h1 : 1 - ‖pp Z i‖ ≤ ‖dd Z i‖ := by
    have := pp_dd_sq hZ i
    nlinarith [norm_nonneg (pp Z i), norm_nonneg (dd Z i)]
  calc ‖(1 - ‖pp Z i‖) • mm Z i - dd Z i‖ ≤ ‖(1 - ‖pp Z i‖) • mm Z i‖ + ‖dd Z i‖ :=
        norm_sub_le _ _
    _ = (1 - ‖pp Z i‖) + ‖dd Z i‖ := by
        rw [norm_smul, mm_norm hZ i hd, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    _ ≤ 2 * ‖dd Z i‖ := by linarith

omit hZ in
theorem dd_le_of_sym {W : Points 8} (hW : ∀ i, W (i + 4) = tau (W i)) {r : ℝ}
    (hr : ∀ i, ‖Z i - W i‖ ≤ r) (i : Fin 8) : ‖dd Z i‖ ≤ r := by
  have hWi : W i = tau (W (i + 4)) := by rw [hW i, tau_tau]
  have e : dd Z i = (1 / 2 : ℝ) • ((Z i - W i) - tau (Z (i + 4) - W (i + 4))) := by
    unfold dd Zp; rw [tau_sub, ← hWi]; congr 1; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have := norm_sub_le (Z i - W i) (tau (Z (i + 4) - W (i + 4)))
  rw [norm_tau] at this
  linarith [hr i, hr (i + 4)]

omit hZ in
theorem dd_zero_of (h04 : Z 4 = tau (Z 0)) : dd Z 0 = 0 := by
  unfold dd Zp
  rw [show (0 : Fin 8) + 4 = 4 from rfl, h04, tau_tau, sub_self, smul_zero]

end arcdata

end Sphere.Work.M545
