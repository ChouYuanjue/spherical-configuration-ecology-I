/- Adapted from SphereWork/M537/Bounds.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Sides
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# M537：一阶定量估计

点组每点离编码不超过 `r` 时：两层的半转点对和的长度之半离 `√q` 不超过 `r`；
内积变化不超过 `2r`；倾斜角 `φ` 不超过 `13r`。
后者用 `arccos n₃ ≤ (π/2)‖n - e₃‖`（Jordan 不等式）与单位化的 Lipschitz 估计。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 两个一般估计 -/

theorem norm_normalize_sub {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx0 := hx'.ne'
  have hy0 := hy'.ne'
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = (‖x‖⁻¹ - ‖y‖⁻¹) • x + ‖y‖⁻¹ • (x - y) := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ ≤ ‖x - y‖ / ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by
      rw [show ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) by field_simp, abs_div,
        abs_of_pos (mul_pos hx' hy')]
      field_simp
    rw [e2]
    apply div_le_div_of_nonneg_right _ hy'.le
    rw [norm_sub_rev x y]
    exact abs_norm_sub_norm_le y x
  have h2 : ‖‖y‖⁻¹ • (x - y)‖ = ‖x - y‖ / ‖y‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x + ‖y‖⁻¹ • (x - y)‖
      ≤ ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ + ‖‖y‖⁻¹ • (x - y)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by rw [h2]; linarith
    _ = 2 * ‖x - y‖ / ‖y‖ := by ring

/-- 单位向量与竖直方向的夹角不超过 `(π/2)‖n - e₃‖`。 -/
theorem arccos_le_norm {n : E} (hn : ‖n‖ = 1) :
    Real.arccos (n 2) ≤ Real.pi / 2 * ‖n - xyz 0 0 1‖ := by
  have hc : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := ip_self n
    rw [real_inner_self_eq_norm_sq, hn] at h
    linarith
  have hlo : -1 ≤ n 2 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2 + 1)]
  have hhi : n 2 ≤ 1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2 - 1)]
  set φ := Real.arccos (n 2) with hφ
  have h0 : 0 ≤ φ := Real.arccos_nonneg _
  have hπ : φ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos φ = n 2 := Real.cos_arccos hlo hhi
  have hsq : ‖n - xyz 0 0 1‖ ^ 2 = 2 * (1 - n 2) := by
    rw [← real_inner_self_eq_norm_sq, ip_self]
    simp only [PiLp.sub_apply, xyz_apply0, xyz_apply1, xyz_apply2]
    nlinarith [hc]
  set S := Real.sin (φ / 2) with hS
  have hhalf : 1 - Real.cos φ = 2 * S ^ 2 := by
    have h1 : Real.cos φ = Real.cos (2 * (φ / 2)) := by ring_nf
    rw [h1, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (φ / 2)
    rw [hS]
    linarith
  have hS0 : 0 ≤ S := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hJ : 2 / Real.pi * (φ / 2) ≤ S := Real.mul_le_sin (by linarith) (by linarith)
  have hN : ‖n - xyz 0 0 1‖ = 2 * S := by
    have h2 : ‖n - xyz 0 0 1‖ ^ 2 = (2 * S) ^ 2 := by
      rw [hsq, ← hcos]
      nlinarith [hhalf]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  rw [hN]
  have hpi : 0 < Real.pi := Real.pi_pos
  have e : Real.pi * (2 / Real.pi * (φ / 2)) = φ := by field_simp
  have := mul_le_mul_of_nonneg_left hJ hpi.le
  rw [e] at this
  linarith

/-! ## 标架下的倾斜角 -/

section frame
variable {X : Points 8} (hX : ∀ j, ‖X j‖ = 1) (hs : sv X ≠ 0) (hd : dv X ≠ 0)
include hX hs hd

theorem oddSum_nrm :
    oddSum (nrm X) = frameO (unit_of_ne hd) (unit_of_ne hs) (f1v_f3v hX) (X 1 + X 5) := by
  unfold oddSum
  rw [nrm_frameO hX hs hd, nrm_frameO hX hs hd, map_add]

theorem norm_oddSum_nrm : ‖oddSum (nrm X)‖ = ‖X 1 + X 5‖ := by
  rw [oddSum_nrm hX hs hd, LinearIsometryEquiv.norm_map]

theorem ez_frame :
    frameO (unit_of_ne hd) (unit_of_ne hs) (f1v_f3v hX) (f3v X) = xyz 0 0 1 := by
  show xyz ⟪f3v X, f1v X⟫ ⟪f3v X, cross (f3v X) (f1v X)⟫ ⟪f3v X, f3v X⟫ = xyz 0 0 1
  have h1 : ⟪f3v X, f1v X⟫ = 0 := by rw [real_inner_comm]; exact f1v_f3v hX
  have h2 : ⟪f3v X, cross (f3v X) (f1v X)⟫ = 0 := inner_cross_self_left _ _
  have h3 : ⟪f3v X, f3v X⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have : ‖f3v X‖ = 1 := unit_of_ne hs
    rw [this]; norm_num
  rw [h1, h2, h3]

theorem nvec_sub_ez :
    ‖nvec (nrm X) - xyz 0 0 1‖ = ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - f3v X‖ := by
  have e1 : nvec (nrm X) = frameO (unit_of_ne hd) (unit_of_ne hs) (f1v_f3v hX)
      (‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5))) := by
    unfold nvec
    rw [oddSum_nrm hX hs hd, LinearIsometryEquiv.norm_map, map_smul, map_neg, norm_neg,
      smul_neg]
  rw [e1, ← ez_frame hX hs hd, ← map_sub, LinearIsometryEquiv.norm_map]

theorem oddSum_ne (hS : X 1 + X 5 ≠ 0) : oddSum (nrm X) ≠ 0 := by
  intro h
  apply hS
  rw [← norm_eq_zero, ← norm_oddSum_nrm hX hs hd, h, norm_zero]

theorem phi_le (hS : X 1 + X 5 ≠ 0) :
    phi (nrm X) ≤ Real.pi / 2 * ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - f3v X‖ := by
  rw [← nvec_sub_ez hX hs hd]
  exact arccos_le_norm (nvec_norm (oddSum_ne hX hs hd hS))

end frame

/-! ## 编码处的量 -/

theorem odd_O : optEight 1 + optEight 5 = xyz 0 0 (-(2 * zq)) := by
  rw [optEight_ring8, ring8_1, ring8_5, xyz_add]
  exact xyz_ext (by ring) (by ring) (by ring)

theorem norm_ez2 : ‖xyz 0 0 (2 * zq)‖ = 2 * zq := by
  rw [norm_xyz3]
  have : (0 : ℝ) ^ 2 + 0 ^ 2 + (2 * zq) ^ 2 = (2 * zq) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by have := zq_pos; positivity)]

theorem norm_sv_O : ‖optEight 0 + optEight 4‖ = 2 * zq := by
  have := sv_O
  unfold sv at this
  rw [this, norm_ez2]

theorem xyz_neg (a b c : ℝ) : -xyz a b c = xyz (-a) (-b) (-c) := by
  rw [← neg_one_smul ℝ (xyz a b c), xyz_smul]
  exact xyz_ext (by ring) (by ring) (by ring)

theorem odd_O' : optEight 1 + optEight 5 = -xyz 0 0 (2 * zq) := by
  rw [odd_O, xyz_neg]
  exact xyz_ext (by ring) (by ring) rfl

theorem norm_odd_O : ‖optEight 1 + optEight 5‖ = 2 * zq := by
  rw [odd_O', norm_neg, norm_ez2]

theorem O_C01 : ⟪optEight 0, optEight 1⟫ = codeQ := by
  obtain ⟨h1, h2, h3, h4⟩ := code_facts
  rw [optEight_ring8, ip_ring8 h3 h3 h3 h3 h4]
  show Qp zq zq cq = codeQ
  unfold Qp
  linarith

theorem O_C12 : ⟪optEight 1, optEight 2⟫ = codeQ := by
  obtain ⟨h1, h2, h3, h4⟩ := code_facts
  rw [optEight_ring8, ip_ring8 h3 h3 h3 h3 h4]
  show Qp zq zq cq = codeQ
  unfold Qp
  linarith

/-! ## 离编码 `r` 的点组 -/

section close
variable {X : Points 8} {r : ℝ} (hXO : ∀ i, ‖optEight i - X i‖ ≤ r)
include hXO

theorem sum_close (i j : Fin 8) :
    ‖(X i + X j) - (optEight i + optEight j)‖ ≤ 2 * r := by
  calc ‖(X i + X j) - (optEight i + optEight j)‖
      = ‖(X i - optEight i) + (X j - optEight j)‖ := by congr 1; abel
    _ ≤ ‖X i - optEight i‖ + ‖X j - optEight j‖ := norm_add_le _ _
    _ ≤ r + r := by
        rw [norm_sub_rev (X i), norm_sub_rev (X j)]
        exact add_le_add (hXO i) (hXO j)
    _ = 2 * r := by ring

theorem half_close {i j : Fin 8} (h : ‖optEight i + optEight j‖ = 2 * zq) :
    |‖X i + X j‖ / 2 - zq| ≤ r := by
  have h1 := abs_norm_sub_norm_le (X i + X j) (optEight i + optEight j)
  rw [h] at h1
  have h2 := sum_close hXO i j
  have e : ‖X i + X j‖ / 2 - zq = (‖X i + X j‖ - 2 * zq) / 2 := by ring
  rw [e, abs_div, abs_two]
  linarith

theorem inner_close (hX : ∀ j, ‖X j‖ = 1) (i j : Fin 8) :
    |⟪X i, X j⟫ - ⟪optEight i, optEight j⟫| ≤ 2 * r := by
  have e : ⟪X i, X j⟫ - ⟪optEight i, optEight j⟫ =
      ⟪X i - optEight i, X j⟫ + ⟪optEight i, X j - optEight j⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have a1 := abs_real_inner_le_norm (X i - optEight i) (X j)
  have a2 := abs_real_inner_le_norm (optEight i) (X j - optEight j)
  rw [hX j, mul_one, norm_sub_rev] at a1
  rw [optEight_norm i, one_mul, norm_sub_rev] at a2
  calc |⟪X i - optEight i, X j⟫ + ⟪optEight i, X j - optEight j⟫|
      ≤ |⟪X i - optEight i, X j⟫| + |⟪optEight i, X j - optEight j⟫| := abs_add_le _ _
    _ ≤ r + r := add_le_add (a1.trans (hXO i)) (a2.trans (hXO j))
    _ = 2 * r := by ring

theorem phi_close (hX : ∀ j, ‖X j‖ = 1) (hs : sv X ≠ 0) (hd : dv X ≠ 0)
    (hS : X 1 + X 5 ≠ 0) : phi (nrm X) ≤ 13 * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hXO 0)
  have hz := zq_pos
  have hzq : 0.511 < zq := sqrt_q_bounds.1
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  set y := xyz 0 0 (2 * zq) with hydef
  have hny : ‖y‖ = 2 * zq := norm_ez2
  have hy : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hny
    linarith
  have hsvO : sv optEight = y := sv_O
  have hoddO : optEight 1 + optEight 5 = -y := odd_O'
  have h := phi_le hX hs hd hS
  have t1 : ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - ‖y‖⁻¹ • y‖ ≤ 2 * (2 * r) / (2 * zq) := by
    have h1 := norm_normalize_sub (neg_ne_zero.mpr hS) hy
    refine h1.trans ?_
    rw [hny]
    have hc : ‖-(X 1 + X 5) - y‖ ≤ 2 * r := by
      have h2 := sum_close hXO 1 5
      rw [hoddO] at h2
      calc ‖-(X 1 + X 5) - y‖ = ‖(X 1 + X 5) - -y‖ := by
            rw [← norm_neg]; congr 1; abel
        _ ≤ 2 * r := h2
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have t2 : ‖f3v X - ‖y‖⁻¹ • y‖ ≤ 2 * (2 * r) / (2 * zq) := by
    have h1 := norm_normalize_sub hs hy
    refine h1.trans ?_
    rw [hny]
    have hc : ‖sv X - y‖ ≤ 2 * r := by
      rw [← hsvO]
      exact sum_close hXO 0 4
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have t3 : ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - f3v X‖ ≤
      2 * (2 * r) / (2 * zq) + 2 * (2 * r) / (2 * zq) := by
    calc ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - f3v X‖
        = ‖(‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - ‖y‖⁻¹ • y) - (f3v X - ‖y‖⁻¹ • y)‖ := by
          congr 1; abel
      _ ≤ ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - ‖y‖⁻¹ • y‖ + ‖f3v X - ‖y‖⁻¹ • y‖ :=
          norm_sub_le _ _
      _ ≤ _ := add_le_add t1 t2
  have e : 2 * (2 * r) / (2 * zq) + 2 * (2 * r) / (2 * zq) = 4 * r / zq := by
    field_simp; ring
  rw [e] at t3
  have hfin : Real.pi / 2 * (4 * r / zq) ≤ 13 * r := by
    rw [show Real.pi / 2 * (4 * r / zq) = (2 * Real.pi) * r / zq by ring, div_le_iff₀ hz]
    nlinarith [mul_nonneg hr (by linarith : (0 : ℝ) ≤ 13 * zq - 2 * Real.pi)]
  calc phi (nrm X) ≤ Real.pi / 2 * ‖‖-(X 1 + X 5)‖⁻¹ • (-(X 1 + X 5)) - f3v X‖ := h
    _ ≤ Real.pi / 2 * (4 * r / zq) := mul_le_mul_of_nonneg_left t3 (by positivity)
    _ ≤ 13 * r := hfin

end close

end Sphere.Proofs.M549Work
