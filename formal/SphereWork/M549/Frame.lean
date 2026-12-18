/- Adapted from SphereWork/M537/Frame.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Equal
import SphereWork.M549.Good

/-!
# M537：由上环确定的正交标架

对两两相邻内积都为 `M` 的上环 `X_0, X_2, X_4, X_6`，取 `f₃ = (X_0 + X_4)/‖X_0 + X_4‖`、
`f₁ = (X_0 - X_4)/‖X_0 - X_4‖`、`f₂ = f₃ × f₁`。三者单位正交，坐标映射
`x ↦ (⟪x, f₁⟫, ⟪x, f₂⟫, ⟪x, f₃⟫)` 是线性等距。在新坐标下上环为
`(Ra, 0, a)`、`(0, ±Rh, h)`、`(-Ra, 0, a)`、`(0, ∓Rh, h)`，其中 `a = ‖X_0 + X_4‖/2`，`ah = M`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 叉积 -/

def cross (u w : E) : E :=
  xyz (u 1 * w 2 - u 2 * w 1) (u 2 * w 0 - u 0 * w 2) (u 0 * w 1 - u 1 * w 0)

theorem cross_apply (u w : E) : cross u w 0 = u 1 * w 2 - u 2 * w 1 ∧
    cross u w 1 = u 2 * w 0 - u 0 * w 2 ∧ cross u w 2 = u 0 * w 1 - u 1 * w 0 :=
  ⟨rfl, rfl, rfl⟩

theorem inner_cross_self_left (u w : E) : ⟪u, cross u w⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem inner_cross_self_right (u w : E) : ⟪w, cross u w⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

/-! ## 标架坐标 -/

def fmap (f1 f2 f3 : E) (x : E) : E := xyz ⟪x, f1⟫ ⟪x, f2⟫ ⟪x, f3⟫

def fmapLM (f1 f2 f3 : E) : E →ₗ[ℝ] E where
  toFun := fmap f1 f2 f3
  map_add' x y := by
    ext k; fin_cases k <;> simp [fmap, xyz, inner_add_left]
  map_smul' r x := by
    ext k; fin_cases k <;> simp [fmap, xyz, real_inner_smul_left]

/-- 单位正交向量 `a, c` 与 `c × a` 的 Parseval 等式。 -/
theorem parseval {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) (x : E) :
    ⟪x, a⟫ ^ 2 + ⟪x, cross c a⟫ ^ 2 + ⟪x, c⟫ ^ 2 = ⟪x, x⟫ := by
  have ha2 := ip_self a
  rw [real_inner_self_eq_norm_sq, ha] at ha2
  have hc2 := ip_self c
  rw [real_inner_self_eq_norm_sq, hc] at hc2
  rw [ip] at hac
  simp only [ip, cross, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination
    (-((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) -
      (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) ^ 2)) * ha2 +
    (-((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) ^ 2)) * hc2 +
    (2 * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) * (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) -
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)) * hac

theorem fmap_norm {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) (x : E) :
    ‖fmap a (cross c a) c x‖ = ‖x‖ := by
  apply norm_of_sq
  rw [fmap, inner_xyz, ← parseval ha hc hac x]
  ring

/-- 标架给出的线性等距。 -/
def frameO {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) : O :=
  mkO (fmapLM a (cross c a) c) (fmap_norm ha hc hac)

theorem frameO_apply {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) (x : E) :
    frameO ha hc hac x = xyz ⟪x, a⟫ ⟪x, cross c a⟫ ⟪x, c⟫ := rfl

/-! ## 上环的标架 -/

/-- 上环对径两点之和与差。 -/
def sv (X : Points 8) : E := X 0 + X 4
def dv (X : Points 8) : E := X 0 - X 4
def f3v (X : Points 8) : E := ‖sv X‖⁻¹ • sv X
def f1v (X : Points 8) : E := ‖dv X‖⁻¹ • dv X

theorem unit_of_ne {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

section ring
variable {M : ℝ} {X : Points 8} (hX : ∀ j, ‖X j‖ = 1)
include hX

theorem sv_dv_sq : ‖sv X‖ ^ 2 + ‖dv X‖ ^ 2 = 4 := by
  unfold sv dv
  rw [norm_add_sq_real, norm_sub_sq_real, hX 0, hX 4]
  ring

theorem f1v_f3v : ⟪f1v X, f3v X⟫ = 0 := by
  unfold f1v f3v sv dv
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX 0, hX 4,
    real_inner_comm (X 4) (X 0)]
  ring

omit hX in
theorem X0_split (hs : sv X ≠ 0) (hd : dv X ≠ 0) :
    X 0 = (‖sv X‖ / 2) • f3v X + (‖dv X‖ / 2) • f1v X := by
  unfold f3v f1v
  rw [smul_smul, smul_smul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd)]
  unfold sv dv
  ext k
  simp
  ring

omit hX in
theorem X4_split (hs : sv X ≠ 0) (hd : dv X ≠ 0) :
    X 4 = (‖sv X‖ / 2) • f3v X - (‖dv X‖ / 2) • f1v X := by
  unfold f3v f1v
  rw [smul_smul, smul_smul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd)]
  unfold sv dv
  ext k
  simp
  ring

/-- 上环在标架中的坐标。 -/
theorem ring_coords (hA : ∀ i, ⟪X i, X (i + 2)⟫ = M) (hs : sv X ≠ 0) (hd : dv X ≠ 0) :
    (⟪X 0, f1v X⟫ = ‖dv X‖ / 2 ∧ ⟪X 0, cross (f3v X) (f1v X)⟫ = 0 ∧ ⟪X 0, f3v X⟫ = ‖sv X‖ / 2) ∧
    (⟪X 4, f1v X⟫ = -(‖dv X‖ / 2) ∧ ⟪X 4, cross (f3v X) (f1v X)⟫ = 0 ∧
      ⟪X 4, f3v X⟫ = ‖sv X‖ / 2) ∧
    (⟪X 2, f1v X⟫ = 0 ∧ ⟪X 2, f3v X⟫ = 2 * M / ‖sv X‖) ∧
    (⟪X 6, f1v X⟫ = 0 ∧ ⟪X 6, f3v X⟫ = 2 * M / ‖sv X‖) := by
  have h1 := unit_of_ne hs
  have h2 := unit_of_ne hd
  have horth := f1v_f3v hX
  have e0 := X0_split hs hd
  have e4 := X4_split hs hd
  have hsn : 0 < ‖sv X‖ := norm_pos_iff.mpr hs
  have hdn : 0 < ‖dv X‖ := norm_pos_iff.mpr hd
  have c1 := inner_cross_self_left (f3v X) (f1v X)
  have c2 := inner_cross_self_right (f3v X) (f1v X)
  have u1 : ⟪f1v X, f1v X⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; unfold f1v; rw [h2]; norm_num
  have u3 : ⟪f3v X, f3v X⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; unfold f3v; rw [h1]; norm_num
  have o31 : ⟪f3v X, f1v X⟫ = 0 := by rw [real_inner_comm]; exact horth
  -- 下标 2, 6 的内积
  have a02 : ⟪X 0, X 2⟫ = M := hA 0
  have a24 : ⟪X 2, X 4⟫ = M := hA 2
  have a46 : ⟪X 4, X 6⟫ = M := hA 4
  have a60 : ⟪X 6, X 0⟫ = M := hA 6
  have hs2 : ⟪X 2, sv X⟫ = 2 * M := by
    unfold sv; rw [inner_add_right, real_inner_comm, a02, a24]; ring
  have hd2 : ⟪X 2, dv X⟫ = 0 := by
    unfold dv; rw [inner_sub_right, real_inner_comm, a02, a24]; ring
  have hs6 : ⟪X 6, sv X⟫ = 2 * M := by
    unfold sv; rw [inner_add_right, a60, real_inner_comm, a46]; ring
  have hd6 : ⟪X 6, dv X⟫ = 0 := by
    unfold dv; rw [inner_sub_right, a60, real_inner_comm, a46]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, u1, o31]; ring
  · rw [e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, c1, c2]; ring
  · rw [e0, inner_add_left, real_inner_smul_left, real_inner_smul_left, u3, horth]; ring
  · rw [e4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, u1, o31]; ring
  · rw [e4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, c1, c2]; ring
  · rw [e4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, u3, horth]; ring
  · unfold f1v; rw [real_inner_smul_right, hd2, mul_zero]
  · unfold f3v; rw [real_inner_smul_right, hs2]; field_simp
  · unfold f1v; rw [real_inner_smul_right, hd6, mul_zero]
  · unfold f3v; rw [real_inner_smul_right, hs6]; field_simp

end ring

end Sphere.Proofs.M549Work
