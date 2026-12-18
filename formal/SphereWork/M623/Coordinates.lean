/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Coordinates.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
/-
Adapted by @inertia42 from the same author's M624, PR #847, commit
f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
This file retains the M624 coordinate and derivative tables in the M622 namespace.
-/
/-
Adapted by @inertia42 from @Fenyutanchan's M610 (PR #807) in this project,
formal/SphereWork/M610/ at 49a0b18657115d659975d253bac5a0cf8c05683c.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/807
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
The coordinate table and derivative computations are from Trig and Expand.
Only the critical-mode coordinates and first variation from Final and Ident
are needed here.
-/
import SphereTasks.Part6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FunProp

/-!
# 双锥的坐标

记 `r = √5`，`c₁ = cos 72° = (r - 1)/4`，`c₂ = cos 144° = -(r + 1)/4`，`s₁ = sin 72°`，
`s₂ = sin 144° = s₁ (r - 1)/2`，`s₁² = (5 + r)/8`。双锥的七个点为两极与
`(1, 0)`、`(c₁, s₁)`、`(c₂, s₂)`、`(c₂, -s₂)`、`(c₁, -s₁)`；临界方向在赤道点的竖直分量为
`z₁ cos 2θ + z₂ sin 2θ`。两两内积只取 `-1, 0, c₁, c₂`。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Proofs.M623
open Sphere Sphere.Tasks Real

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [ip]; rfl

theorem xyz_eta (p : E) : p = xyz (p 0) (p 1) (p 2) := by
  ext k; fin_cases k <;> rfl

theorem ext3 {v w : E} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  rw [xyz_eta v, xyz_eta w, h0, h1, h2]

/-! ## 常数 -/

/-- `√5`。 -/
def r5 : ℝ := Real.sqrt 5
/-- `sin 72°`。 -/
def s1 : ℝ := Real.sin (2 * π / 5)
def c1 : ℝ := (r5 - 1) / 4
def c2 : ℝ := -(r5 + 1) / 4
def s2 : ℝ := s1 * (r5 - 1) / 2

theorem r5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem r5_pos : 0 < r5 := Real.sqrt_pos.mpr (by norm_num)

theorem r5_bounds : 2.236 < r5 ∧ r5 < 2.2361 := by
  have h := r5_sq
  constructor <;> nlinarith [r5_pos]

theorem cos72 : Real.cos (2 * π / 5) = c1 := by
  have h := Real.cos_pi_div_five
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, h]
  unfold c1 r5
  have h5 := r5_sq
  unfold r5 at h5
  linear_combination (1 / 8 : ℝ) * h5

theorem s1_pos : 0 < s1 :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem s1_sq : s1 ^ 2 = (5 + r5) / 8 := by
  have h := Real.sin_sq_add_cos_sq (2 * π / 5)
  rw [cos72] at h
  unfold c1 at h
  unfold s1
  linear_combination h - (1 / 16 : ℝ) * r5_sq

theorem cos144 : Real.cos (2 * (2 * π / 5)) = c2 := by
  rw [Real.cos_two_mul, cos72]
  unfold c1 c2
  linear_combination (1 / 8 : ℝ) * r5_sq

theorem sin144 : Real.sin (2 * (2 * π / 5)) = s2 := by
  rw [Real.sin_two_mul, cos72]
  unfold c1 s2 s1
  ring

/-! ## 双锥 -/

/-- 双锥的显式坐标。 -/
def B : Points 7 :=
  ![xyz 0 0 1, xyz 0 0 (-1), xyz 1 0 0, xyz c1 s1 0, xyz c2 s2 0, xyz c2 (-s2) 0,
    xyz c1 (-s1) 0]

theorem polar_zero (a : ℝ) : polar 0 a = xyz (Real.cos a) (Real.sin a) 0 := by
  simp [polar]

theorem bip_eq : bipyramid = B := by
  funext i
  fin_cases i
  · rfl
  · rfl
  all_goals
    simp only [bipyramid, Fin.reduceFinMk, Fin.isValue]
    norm_num
    rw [polar_zero]
  · rw [Real.cos_zero, Real.sin_zero]; rfl
  · rw [cos72]; rfl
  · rw [cos144, sin144]; rfl
  · rw [show (3 : ℝ) * (2 * π / 5) = 2 * π - 2 * (2 * π / 5) by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, cos144, sin144]; rfl
  · rw [show (4 : ℝ) * (2 * π / 5) = 2 * π - 2 * π / 5 by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, cos72]; rfl

open scoped Topology

theorem cs1 : c1 ^ 2 + s1 ^ 2 = 1 := by
  rw [s1_sq]; unfold c1; linear_combination (1 / 16 : ℝ) * r5_sq

theorem cs2 : c2 ^ 2 + s2 ^ 2 = 1 := by
  unfold c2 s2
  linear_combination ((r5 - 1) ^ 2 / 4) * s1_sq + ((r5 + 5) / 32) * r5_sq

/-! ## 内积表 -/

theorem ipB_0_1 : ⟪B 0, B 1⟫ = -1 := by
  show ⟪xyz 0 0 1, xyz 0 0 (-1)⟫ = -1
  rw [inner_xyz]
  ring

theorem ipB_0_2 : ⟪B 0, B 2⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz 1 0 0⟫ = 0
  rw [inner_xyz]
  ring

theorem ipB_0_3 : ⟪B 0, B 3⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c1 s1 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_0_4 : ⟪B 0, B 4⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c2 s2 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_0_5 : ⟪B 0, B 5⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c2 (-s2) 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_0_6 : ⟪B 0, B 6⟫ = 0 := by
  show ⟪xyz 0 0 1, xyz c1 (-s1) 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_1_2 : ⟪B 1, B 2⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz 1 0 0⟫ = 0
  rw [inner_xyz]
  ring

theorem ipB_1_3 : ⟪B 1, B 3⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c1 s1 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_1_4 : ⟪B 1, B 4⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c2 s2 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_1_5 : ⟪B 1, B 5⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c2 (-s2) 0⟫ = 0
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_1_6 : ⟪B 1, B 6⟫ = 0 := by
  show ⟪xyz 0 0 (-1), xyz c1 (-s1) 0⟫ = 0
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_2_3 : ⟪B 2, B 3⟫ = c1 := by
  show ⟪xyz 1 0 0, xyz c1 s1 0⟫ = c1
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_2_4 : ⟪B 2, B 4⟫ = c2 := by
  show ⟪xyz 1 0 0, xyz c2 s2 0⟫ = c2
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_2_5 : ⟪B 2, B 5⟫ = c2 := by
  show ⟪xyz 1 0 0, xyz c2 (-s2) 0⟫ = c2
  rw [inner_xyz]
  unfold c2 s2
  ring

theorem ipB_2_6 : ⟪B 2, B 6⟫ = c1 := by
  show ⟪xyz 1 0 0, xyz c1 (-s1) 0⟫ = c1
  rw [inner_xyz]
  unfold c1
  ring

theorem ipB_3_4 : ⟪B 3, B 4⟫ = c1 := by
  show ⟪xyz c1 s1 0, xyz c2 s2 0⟫ = c1
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (0) * r5_sq + (r5/2 - 1/2) * s1_sq

theorem ipB_3_5 : ⟪B 3, B 5⟫ = c2 := by
  show ⟪xyz c1 s1 0, xyz c2 (-s2) 0⟫ = c2
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (-1/8) * r5_sq + (1/2 - r5/2) * s1_sq

theorem ipB_3_6 : ⟪B 3, B 6⟫ = c2 := by
  show ⟪xyz c1 s1 0, xyz c1 (-s1) 0⟫ = c2
  rw [inner_xyz]
  unfold c1 c2
  linear_combination (1/16) * r5_sq + (-1) * s1_sq

theorem ipB_4_5 : ⟪B 4, B 5⟫ = c1 := by
  show ⟪xyz c2 s2 0, xyz c2 (-s2) 0⟫ = c1
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (-r5/32 - 1/32) * r5_sq + (-r5^2/4 + r5/2 - 1/4) * s1_sq

theorem ipB_4_6 : ⟪B 4, B 6⟫ = c2 := by
  show ⟪xyz c2 s2 0, xyz c1 (-s1) 0⟫ = c2
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (-1/8) * r5_sq + (1/2 - r5/2) * s1_sq

theorem ipB_5_6 : ⟪B 5, B 6⟫ = c1 := by
  show ⟪xyz c2 (-s2) 0, xyz c1 (-s1) 0⟫ = c1
  rw [inner_xyz]
  unfold c1 c2 s2
  linear_combination (0) * r5_sq + (r5/2 - 1/2) * s1_sq


theorem norm_xyz_sq (a b c : ℝ) : ‖xyz a b c‖ ^ 2 = a * a + b * b + c * c := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]

/-! ## 局部坐标 -/

/-- 在方向 `(C, S, 0)` 的赤道点处，方位分量 `a`、竖直分量 `b` 的切向量。 -/
def pt (C S a b : ℝ) : E := xyz (-(S * a)) (C * a) b

/-- 方位分量。 -/
def az (C S : ℝ) (p : E) : ℝ := -S * p 0 + C * p 1

/-- 由十四个局部坐标给出的切向量。 -/
def Wloc (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) : Points 7 :=
  ![xyz aN bN 0, xyz aS bS 0, pt 1 0 a0 b0, pt c1 s1 a1 b1, pt c2 s2 a2 b2, pt c2 (-s2) a3 b3,
    pt c1 (-s1) a4 b4]

theorem loc_point {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1) {p : E} (ht : ⟪xyz C S 0, p⟫ = 0) :
    p = pt C S (az C S p) (p 2) := by
  rw [ip] at ht
  simp only [xyz_apply0, xyz_apply1, xyz_apply2] at ht
  apply ext3
  · show p 0 = -(S * (-S * p 0 + C * p 1))
    linear_combination C * ht - p 0 * hcs
  · show p 1 = C * (-S * p 0 + C * p 1)
    linear_combination S * ht - p 1 * hcs
  · rfl

theorem loc_pole {p : E} {s : ℝ} (hs : s ≠ 0) (ht : ⟪xyz 0 0 s, p⟫ = 0) :
    p = xyz (p 0) (p 1) 0 := by
  rw [ip] at ht
  simp only [xyz_apply0, xyz_apply1, xyz_apply2, zero_mul, zero_add] at ht
  have : p 2 = 0 := by
    rcases mul_eq_zero.mp ht with h | h
    · exact absurd h hs
    · exact h
  apply ext3 <;> simp [xyz_apply0, xyz_apply1, xyz_apply2, this]

/-- 切向量等于其局部坐标给出的向量。 -/
theorem tangent_loc {v : Points 7} (hv : Tangent B v) :
    v = Wloc (az 1 0 (v 2)) (az c1 s1 (v 3)) (az c2 s2 (v 4)) (az c2 (-s2) (v 5))
      (az c1 (-s1) (v 6)) (v 2 2) (v 3 2) (v 4 2) (v 5 2) (v 6 2) (v 0 0) (v 0 1) (v 1 0)
      (v 1 1) := by
  have h1 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have h2 : c2 ^ 2 + (-s2) ^ 2 = 1 := by rw [neg_sq]; exact cs2
  have h3 : c1 ^ 2 + (-s1) ^ 2 = 1 := by rw [neg_sq]; exact cs1
  funext i
  fin_cases i
  · exact loc_pole one_ne_zero (hv 0)
  · exact loc_pole (by norm_num) (hv 1)
  · exact loc_point h1 (hv 2)
  · exact loc_point cs1 (hv 3)
  · exact loc_point cs2 (hv 4)
  · exact loc_point h2 (hv 5)
  · exact loc_point h3 (hv 6)

/-! ## 基础核的导数 -/

theorem invOne_hasDerivAt {t : ℝ} (ht : t ≠ 1) : HasDerivAt invOne (1 / (1 - t) ^ 2) t := by
  have h1 : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h := ((hasDerivAt_id' t).const_sub 1).inv h1
  have e : invOne = fun s => (1 - s)⁻¹ := by funext s; simp [invOne, one_div]
  rw [e]
  convert h using 1
  field_simp

theorem deriv_invOne {t : ℝ} (ht : t ≠ 1) : deriv invOne t = 1 / (1 - t) ^ 2 :=
  (invOne_hasDerivAt ht).deriv

theorem deriv2_invOne {t : ℝ} (ht : t < 1) : iteratedDeriv 2 invOne t = 2 / (1 - t) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv invOne =ᶠ[𝓝 t] fun s => 1 / (1 - s) ^ 2 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact deriv_invOne (ne_of_lt hs)
  rw [hev.deriv_eq]
  have h2 : (1 - t) ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht).symm
  have h1 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  have hd := hc.pow 2
  have hi := hd.inv h1
  have e : (fun s : ℝ => 1 / (1 - s) ^ 2) = fun s : ℝ => ((1 - s) ^ 2)⁻¹ := by
    funext s; rw [one_div]
  have e2 : (fun s : ℝ => ((1 - s) ^ 2)⁻¹) = ((fun s : ℝ => 1 - s) ^ 2)⁻¹ := by
    funext s; simp [Pi.pow_apply, Pi.inv_apply]
  rw [e, e2, hi.deriv]
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem c1_lt : c1 < 1 := by unfold c1; linarith [r5_bounds.2]
theorem c2_lt : c2 < 1 := by unfold c2; linarith [r5_pos]

theorem dv_m1 : deriv invOne (-1) = 1 / 4 := by rw [deriv_invOne (by norm_num)]; norm_num
theorem dv_0 : deriv invOne 0 = 1 := by rw [deriv_invOne (by norm_num)]; norm_num
theorem dv_c1 : deriv invOne c1 = (6 + 2 * r5) / 5 := by
  rw [deriv_invOne c1_lt.ne]
  unfold c1
  rw [div_eq_div_iff (pow_ne_zero 2 (by linarith [r5_bounds.2])) (by norm_num)]
  linear_combination (-(r5 - 7) / 8) * r5_sq
theorem dv_c2 : deriv invOne c2 = (6 - 2 * r5) / 5 := by
  rw [deriv_invOne c2_lt.ne]
  unfold c2
  rw [div_eq_div_iff (pow_ne_zero 2 (by linarith [r5_pos])) (by norm_num)]
  linear_combination ((r5 + 7) / 8) * r5_sq
theorem d2_m1 : iteratedDeriv 2 invOne (-1) = 1 / 4 := by
  rw [deriv2_invOne (by norm_num)]; norm_num
theorem d2_0 : iteratedDeriv 2 invOne 0 = 2 := by rw [deriv2_invOne (by norm_num)]; norm_num
theorem d2_c1 : iteratedDeriv 2 invOne c1 = 16 / 5 + 32 * r5 / 25 := by
  rw [deriv2_invOne c1_lt]
  unfold c1
  rw [div_eq_iff (pow_ne_zero 3 (by linarith [r5_bounds.2]))]
  linear_combination ((2 * r5 ^ 2 - 25 * r5 + 85) / 100) * r5_sq
theorem d2_c2 : iteratedDeriv 2 invOne c2 = 16 / 5 - 32 * r5 / 25 := by
  rw [deriv2_invOne c2_lt]
  unfold c2
  rw [div_eq_iff (pow_ne_zero 3 (by linarith [r5_pos]))]
  linear_combination ((2 * r5 ^ 2 + 25 * r5 + 85) / 100) * r5_sq

theorem cm_eq (z : ℝ × ℝ) : criticalMode z =
    ![0, 0, xyz 0 0 z.1, xyz 0 0 (z.1 * c2 + z.2 * s2), xyz 0 0 (z.1 * c1 + z.2 * -s1),
      xyz 0 0 (z.1 * c1 + z.2 * s1), xyz 0 0 (z.1 * c2 + z.2 * -s2)] := by
  funext i
  fin_cases i
  · simp [criticalMode]
  · simp [criticalMode]
  · simp [criticalMode]
  · simp only [criticalMode]
    norm_num
    rw [cos144, sin144]
  · simp only [criticalMode]
    norm_num
    rw [show (2 : ℝ) * (2 * (2 * π / 5)) = 2 * π - 2 * π / 5 by ring, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, cos72]
    congr 1; simp only [s1]; ring
  · simp only [criticalMode]
    norm_num
    rw [show (2 : ℝ) * (3 * (2 * π / 5)) = 2 * π / 5 + 2 * π by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi, cos72]
    rfl
  · simp only [criticalMode]
    norm_num
    rw [show (2 : ℝ) * (4 * (2 * π / 5)) = (2 * π - 2 * (2 * π / 5)) + 2 * π by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      cos144, sin144]
    congr 1; ring

theorem fv_loc (f : ℝ → ℝ) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS : ℝ) :
    firstVar f B (Wloc a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 aN bN aS bS) = 0 := by
  simp only [firstVar, Finset.sum_filter, Fin.sum_univ_seven, Fin.isValue, Fin.reduceLT,
    ↓reduceIte, ipB_0_1, ipB_0_2, ipB_0_3, ipB_0_4, ipB_0_5, ipB_0_6, ipB_1_2, ipB_1_3, ipB_1_4,
        ipB_1_5, ipB_1_6, ipB_2_3, ipB_2_4, ipB_2_5, ipB_2_6, ipB_3_4, ipB_3_5, ipB_3_6, ipB_4_5,
        ipB_4_6, ipB_5_6]
  generalize deriv f (-1) = dA
  generalize deriv f 0 = dB
  generalize deriv f c1 = dC
  generalize deriv f c2 = dD
  simp only [edgeD, Wloc, B, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_xyz]
  simp only [c1, c2, s2]
  linear_combination (a1*dC*s1/8 - a1*dD*s1/8 + a2*dC*s1/8 - a2*dD*s1/8 - a3*dC*s1/8 + a3*dD*s1/8 -
      a4*dC*s1/8 + a4*dD*s1/8) * r5_sq + (0) * s1_sq

theorem stationary_all (f : ℝ → ℝ) : Stationary f bipyramid := by
  intro v hv
  rw [bip_eq] at hv ⊢
  rw [tangent_loc hv]
  exact fv_loc f _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem edge_le {i j : Fin 7} (h : i < j) : ⟪bipyramid i,bipyramid j⟫ ≤ pentCos := by
  rw [bip_eq]
  have hp : 0 < c1 := by unfold c1; linarith [r5_bounds.1]
  have hf : c2 < 0 := by unfold c2; linarith [r5_pos]
  change _ ≤ c1
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _) h)
  · exact ipB_0_1.le.trans ((by norm_num : (-1:ℝ) ≤ 0).trans hp.le)
  · exact ipB_0_2.le.trans hp.le
  · exact ipB_0_3.le.trans hp.le
  · exact ipB_0_4.le.trans hp.le
  · exact ipB_0_5.le.trans hp.le
  · exact ipB_0_6.le.trans hp.le
  · exact ipB_1_2.le.trans hp.le
  · exact ipB_1_3.le.trans hp.le
  · exact ipB_1_4.le.trans hp.le
  · exact ipB_1_5.le.trans hp.le
  · exact ipB_1_6.le.trans hp.le
  · exact ipB_2_3.le
  · exact ipB_2_4.le.trans (hf.le.trans hp.le)
  · exact ipB_2_5.le.trans (hf.le.trans hp.le)
  · exact ipB_2_6.le
  · exact ipB_3_4.le
  · exact ipB_3_5.le.trans (hf.le.trans hp.le)
  · exact ipB_3_6.le.trans (hf.le.trans hp.le)
  · exact ipB_4_5.le
  · exact ipB_4_6.le.trans (hf.le.trans hp.le)
  · exact ipB_5_6.le

end Sphere.Proofs.M623
