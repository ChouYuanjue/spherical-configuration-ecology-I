/- Adapted from SphereWork/M537/Odd.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Norm

/-!
# M537：竖轴对称的下环

若下环四点单位、相邻内积都为 `M`，且 `Y_1 + Y_5 = (0, 0, -t)`（`t > 0`），则
`Y_1, Y_5` 高度都为 `-b`（`b = t/2`），水平部分互为相反数；`Y_3, Y_7` 高度都为 `-e`（`be = M`），
水平部分与 `Y_1` 的水平部分正交且互为相反数。按符号即得 `ring8` 的下环：
`(R(b)c, R(b)s, -b)`、`(-R(e)s, R(e)c, -e)` 及其竖轴半转像。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

theorem unit_coords {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1) (j : Fin 8) :
    Y j 0 ^ 2 + Y j 1 ^ 2 + Y j 2 ^ 2 = 1 := by
  have h := ip_self (Y j)
  rw [real_inner_self_eq_norm_sq, hY j] at h
  linarith

/-- 与 `(x₁, y₁)` 正交的向量写成 `λ(-y₁, x₁)`。 -/
theorem perp_form {x1 y1 x3 y3 r2 : ℝ} (hr2 : x1 ^ 2 + y1 ^ 2 = r2) (hpos : 0 < r2)
    (o : x1 * x3 + y1 * y3 = 0) :
    x3 = -((x1 * y3 - y1 * x3) / r2 * y1) ∧ y3 = (x1 * y3 - y1 * x3) / r2 * x1 := by
  set lam := (x1 * y3 - y1 * x3) / r2 with hlam
  have hl : lam * r2 = x1 * y3 - y1 * x3 := by rw [hlam]; field_simp
  constructor
  · have : x3 * r2 = -(lam * y1) * r2 := by
      linear_combination (-x3) * hr2 + y1 * hl + x1 * o
    exact mul_right_cancel₀ hpos.ne' this
  · have : y3 * r2 = lam * x1 * r2 := by
      linear_combination (-y3) * hr2 - x1 * hl + y1 * o
    exact mul_right_cancel₀ hpos.ne' this

section odd
variable {M t : ℝ} {Y : Points 8} (hY : ∀ j, ‖Y j‖ = 1) (hA : ∀ i, ⟪Y i, Y (i + 2)⟫ = M)
  (hsum : Y 1 + Y 5 = xyz 0 0 (-t)) (ht : 0 < t)
include hY hA hsum ht

/-- 下环的坐标。 -/
theorem odd_coords (hinj : Y 3 ≠ Y 7) (hb1 : t / 2 < 1)
    (hpos : 0 < Y 1 0 * Y 3 1 - Y 1 1 * Y 3 0) :
    Y 5 0 = -Y 1 0 ∧ Y 5 1 = -Y 1 1 ∧ Y 1 2 = -(t / 2) ∧ Y 5 2 = -(t / 2) ∧
    Y 3 2 = -(M / (t / 2)) ∧ Y 7 2 = -(M / (t / 2)) ∧
    Y 3 0 = -(R (M / (t / 2)) / R (t / 2) * Y 1 1) ∧
    Y 3 1 = R (M / (t / 2)) / R (t / 2) * Y 1 0 ∧
    Y 7 0 = R (M / (t / 2)) / R (t / 2) * Y 1 1 ∧
    Y 7 1 = -(R (M / (t / 2)) / R (t / 2) * Y 1 0) := by
  have s0 := congrArg (fun v : E => v 0) hsum
  have s1 := congrArg (fun v : E => v 1) hsum
  have s2 := congrArg (fun v : E => v 2) hsum
  simp only [PiLp.add_apply, xyz_apply0, xyz_apply1, xyz_apply2] at s0 s1 s2
  have u1 := unit_coords hY 1
  have u3 := unit_coords hY 3
  have u5 := unit_coords hY 5
  have u7 := unit_coords hY 7
  have h13 := hA 1; have h35 := hA 3; have h57 := hA 5; have h71 := hA 7
  rw [ip] at h13 h35 h57 h71
  simp only [show (1 : Fin 8) + 2 = 3 from rfl, show (3 : Fin 8) + 2 = 5 from rfl,
    show (5 : Fin 8) + 2 = 7 from rfl, show (7 : Fin 8) + 2 = 1 from rfl] at h13 h35 h57 h71
  set x1 := Y 1 0; set y1 := Y 1 1; set z1 := Y 1 2
  set x3 := Y 3 0; set y3 := Y 3 1; set z3 := Y 3 2
  set x5 := Y 5 0; set y5 := Y 5 1; set z5 := Y 5 2
  set x7 := Y 7 0; set y7 := Y 7 1; set z7 := Y 7 2
  have ex5 : x5 = -x1 := by linarith
  have ey5 : y5 = -y1 := by linarith
  have hb0 : 0 < t / 2 := by linarith
  have hzz : (z1 - z5) * (z1 + z5) = 0 := by
    rw [ex5, ey5] at u5; linear_combination u1 - u5
  have hz15 : z1 = z5 := by
    rcases mul_eq_zero.mp hzz with h | h
    · linarith
    · exfalso; linarith
  have ez1 : z1 = -(t / 2) := by linarith
  have ez5 : z5 = -(t / 2) := by linarith
  rw [ex5, ey5, ez5] at h35 h57
  rw [ez1] at h13 h71
  have ez3 : z3 = -(M / (t / 2)) := by field_simp; linarith
  have ez7 : z7 = -(M / (t / 2)) := by field_simp; linarith
  have o3 : x1 * x3 + y1 * y3 = 0 := by linarith
  have o7 : x1 * x7 + y1 * y7 = 0 := by linarith
  have hb2 : (t / 2) ^ 2 ≤ 1 := pow_le_one₀ hb0.le hb1.le
  have hr1 : x1 ^ 2 + y1 ^ 2 = R (t / 2) ^ 2 := by
    rw [R_sq hb2]
    have u1' := u1
    rw [ez1] at u1'
    linear_combination u1'
  have hRb : 0 < R (t / 2) := R_pos (by
    have : (t / 2) ^ 2 < 1 := pow_lt_one₀ hb0.le hb1 two_ne_zero
    exact this)
  have hR2 : 0 < R (t / 2) ^ 2 := by positivity
  have he2 : (M / (t / 2)) ^ 2 ≤ 1 := by
    have : z3 ^ 2 = (M / (t / 2)) ^ 2 := by rw [ez3]; ring
    nlinarith [sq_nonneg x3, sq_nonneg y3]
  have hr3 : x3 ^ 2 + y3 ^ 2 = R (M / (t / 2)) ^ 2 := by
    rw [R_sq he2]; rw [ez3] at u3; linear_combination u3
  have hr7 : x7 ^ 2 + y7 ^ 2 = R (M / (t / 2)) ^ 2 := by
    rw [R_sq he2]; rw [ez7] at u7; linear_combination u7
  obtain ⟨ex3, ey3⟩ := perp_form hr1 hR2 o3
  obtain ⟨ex7, ey7⟩ := perp_form hr1 hR2 o7
  set lam := (x1 * y3 - y1 * x3) / R (t / 2) ^ 2 with hlam
  set mu := (x1 * y7 - y1 * x7) / R (t / 2) ^ 2 with hmu
  have hlam_pos : 0 < lam := by rw [hlam]; exact div_pos hpos hR2
  have hl2 : lam ^ 2 * R (t / 2) ^ 2 = R (M / (t / 2)) ^ 2 := by
    rw [← hr3, ← hr1, ex3, ey3]; ring
  have hm2 : mu ^ 2 * R (t / 2) ^ 2 = R (M / (t / 2)) ^ 2 := by
    rw [← hr7, ← hr1, ex7, ey7]; ring
  have hlam_val : lam = R (M / (t / 2)) / R (t / 2) := by
    rw [eq_div_iff hRb.ne']
    have : (lam * R (t / 2)) ^ 2 = R (M / (t / 2)) ^ 2 := by rw [mul_pow]; exact hl2
    exact (pow_left_inj₀ (by positivity) (R_nonneg _) two_ne_zero).mp this
  have hmu2 : mu ^ 2 = lam ^ 2 := mul_right_cancel₀ hR2.ne' (hm2.trans hl2.symm)
  have hmu_ne : mu ≠ lam := by
    intro heq
    apply hinj
    rw [xyz_eta (Y 3), xyz_eta (Y 7)]
    show xyz x3 y3 z3 = xyz x7 y7 z7
    rw [ex3, ey3, ex7, ey7, ez3, ez7, heq]
  have hmu_val : mu = -lam := by
    have : (mu - lam) * (mu + lam) = 0 := by linear_combination hmu2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith) hmu_ne
    · linarith
  refine ⟨ex5, ey5, ez1, ez5, ez3, ez7, ?_, ?_, ?_, ?_⟩
  · rw [ex3, hlam_val]
  · rw [ey3, hlam_val]
  · rw [ex7, hmu_val, hlam_val]; ring
  · rw [ey7, hmu_val, hlam_val]; ring

end odd

end Sphere.Proofs.M549Work
