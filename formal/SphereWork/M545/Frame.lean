import SphereWork.M545.Equal
import SphereWork.M545.Good

/-!
# M545：由点 `X_0, X_4` 确定的正交标架

取 `f₃ = (X_0 + X_4)/‖X_0 + X_4‖`、`f₁ = (X_0 - X_4)/‖X_0 - X_4‖`、`f₂ = f₃ × f₁`。
对单位点组三者单位正交，坐标映射 `x ↦ (⟪x, f₁⟫, ⟪x, f₂⟫, ⟪x, f₃⟫)` 是线性等距，且
`X_0 = (‖X_0 + X_4‖/2) f₃ + (‖X_0 - X_4‖/2) f₁`、`X_4 = (‖X_0 + X_4‖/2) f₃ - (‖X_0 - X_4‖/2) f₁`。
本文件复制自本人已合并的 `SphereWork/M537/` 同名文件（PR #826），删去了用到步距二等式的
上环坐标。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M545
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

end ring

end Sphere.Work.M545
