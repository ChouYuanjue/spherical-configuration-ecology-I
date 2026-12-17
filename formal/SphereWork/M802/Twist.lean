import SphereWork.M802.Kernel
import SphereTasks.Part8AB
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# M802：扭转立方体的能量二阶导数

扭转立方体上层四点固定，下层四点绕竖直轴转过 `t`。同层的十二个内积与 `t` 无关，
跨层的十六个内积为 `±(2/3) cos t - 1/3` 或 `±(2/3) sin t - 1/3`，各四次。
于是能量为常数加四倍的 `Φ(t)`，在零点的二阶导数为
`4 (-(2/3) g(1/3) + (2/3) g(-1) + (8/9) g'(-1/3))`，其中 `g = f'`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ext3 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  apply PiLp.ext; intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

/-! ## 八个点 -/

/-- 水平半径 `√(2/3)`。 -/
def r : ℝ := √(2 / 3)
/-- 高度 `1/√3`。 -/
def h : ℝ := 1 / √3

theorem hr : r * r = 2 / 3 := Real.mul_self_sqrt (by norm_num)
theorem hh : h * h = 1 / 3 := by
  simp only [h]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

theorem rad : √(1 - (1 / √3) ^ 2) = r := by
  congr 1; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem radh : √(1 - (-h) ^ 2) = r := by
  congr 1; rw [neg_sq]; simp only [h]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

def tc0 (_t : ℝ) : E := xyz r 0 h
def tc1 (_t : ℝ) : E := xyz 0 r h
def tc2 (_t : ℝ) : E := xyz (-r) 0 h
def tc3 (_t : ℝ) : E := xyz 0 (-r) h
def tc4 (t : ℝ) : E := xyz (r * cos t) (r * sin t) (-h)
def tc5 (t : ℝ) : E := xyz (-(r * sin t)) (r * cos t) (-h)
def tc6 (t : ℝ) : E := xyz (-(r * cos t)) (-(r * sin t)) (-h)
def tc7 (t : ℝ) : E := xyz (r * sin t) (-(r * cos t)) (-h)

theorem negh : -1 / √3 = -h := by simp only [h]; ring

theorem tw0 (t : ℝ) : twistedCube t 0 = tc0 t := by
  change polar (1 / √3) (((0 : ℕ) : ℝ) * (π / 2) + 0) = _
  simp only [polar, rad, Nat.cast_zero, zero_mul, add_zero, cos_zero, sin_zero, mul_one, mul_zero]
  rfl
theorem tw1 (t : ℝ) : twistedCube t 1 = tc1 t := by
  change polar (1 / √3) (((1 : ℕ) : ℝ) * (π / 2) + 0) = _
  simp only [polar, rad, Nat.cast_one, one_mul, add_zero, cos_pi_div_two, sin_pi_div_two,
    mul_one, mul_zero]
  rfl
theorem tw2 (t : ℝ) : twistedCube t 2 = tc2 t := by
  change polar (1 / √3) (((2 : ℕ) : ℝ) * (π / 2) + 0) = _
  have e : ((2 : ℕ) : ℝ) * (π / 2) + 0 = π := by push_cast; ring
  simp only [polar, rad, e, cos_pi, sin_pi, mul_neg, mul_one, mul_zero]
  rfl
theorem tw3 (t : ℝ) : twistedCube t 3 = tc3 t := by
  change polar (1 / √3) (((3 : ℕ) : ℝ) * (π / 2) + 0) = _
  have e : ((3 : ℕ) : ℝ) * (π / 2) + 0 = π / 2 + π := by push_cast; ring
  simp only [polar, rad, e, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two, neg_zero,
    mul_neg, mul_one, mul_zero]
  rfl
theorem tw4 (t : ℝ) : twistedCube t 4 = tc4 t := by
  change polar (-1 / √3) (((4 : ℕ) : ℝ) * (π / 2) + t) = _
  have e : ((4 : ℕ) : ℝ) * (π / 2) + t = t + 2 * π := by push_cast; ring
  simp only [polar, negh, radh, e, cos_add_two_pi, sin_add_two_pi]
  rfl
theorem tw5 (t : ℝ) : twistedCube t 5 = tc5 t := by
  change polar (-1 / √3) (((5 : ℕ) : ℝ) * (π / 2) + t) = _
  have e : ((5 : ℕ) : ℝ) * (π / 2) + t = t + π / 2 + 2 * π := by push_cast; ring
  simp only [polar, negh, radh, e, cos_add_two_pi, sin_add_two_pi, cos_add_pi_div_two,
    sin_add_pi_div_two, mul_neg]
  rfl
theorem tw6 (t : ℝ) : twistedCube t 6 = tc6 t := by
  change polar (-1 / √3) (((6 : ℕ) : ℝ) * (π / 2) + t) = _
  have e : ((6 : ℕ) : ℝ) * (π / 2) + t = t + π + 2 * π := by push_cast; ring
  simp only [polar, negh, radh, e, cos_add_two_pi, sin_add_two_pi, cos_add_pi, sin_add_pi,
    mul_neg]
  rfl
theorem tw7 (t : ℝ) : twistedCube t 7 = tc7 t := by
  change polar (-1 / √3) (((7 : ℕ) : ℝ) * (π / 2) + t) = _
  have e : ((7 : ℕ) : ℝ) * (π / 2) + t = t + π / 2 + π + 2 * π := by push_cast; ring
  simp only [polar, negh, radh, e, cos_add_two_pi, sin_add_two_pi, cos_add_pi, sin_add_pi,
    cos_add_pi_div_two, sin_add_pi_div_two, mul_neg, neg_neg]
  rfl

/-! ## 二十八个内积 -/

theorem ip01 (t : ℝ) : ⟪tc0 t, tc1 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc1, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip02 (t : ℝ) : ⟪tc0 t, tc2 t⟫ = -1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc2, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * 1) * hr + (1) * hh + (0 / 1) * hcs

theorem ip03 (t : ℝ) : ⟪tc0 t, tc3 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc3, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip04 (t : ℝ) : ⟪tc0 t, tc4 t⟫ = 2 / 3 * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc4, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip05 (t : ℝ) : ⟪tc0 t, tc5 t⟫ = -(2 / 3) * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc5, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip06 (t : ℝ) : ⟪tc0 t, tc6 t⟫ = -(2 / 3) * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc6, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip07 (t : ℝ) : ⟪tc0 t, tc7 t⟫ = 2 / 3 * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc0, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip12 (t : ℝ) : ⟪tc1 t, tc2 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc1, tc2, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip13 (t : ℝ) : ⟪tc1 t, tc3 t⟫ = -1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc1, tc3, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * 1) * hr + (1) * hh + (0 / 1) * hcs

theorem ip14 (t : ℝ) : ⟪tc1 t, tc4 t⟫ = 2 / 3 * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc1, tc4, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip15 (t : ℝ) : ⟪tc1 t, tc5 t⟫ = 2 / 3 * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc1, tc5, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip16 (t : ℝ) : ⟪tc1 t, tc6 t⟫ = -(2 / 3) * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc1, tc6, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip17 (t : ℝ) : ⟪tc1 t, tc7 t⟫ = -(2 / 3) * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc1, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip23 (t : ℝ) : ⟪tc2 t, tc3 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc2, tc3, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip24 (t : ℝ) : ⟪tc2 t, tc4 t⟫ = -(2 / 3) * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc2, tc4, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip25 (t : ℝ) : ⟪tc2 t, tc5 t⟫ = 2 / 3 * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc2, tc5, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip26 (t : ℝ) : ⟪tc2 t, tc6 t⟫ = 2 / 3 * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc2, tc6, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip27 (t : ℝ) : ⟪tc2 t, tc7 t⟫ = -(2 / 3) * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc2, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip34 (t : ℝ) : ⟪tc3 t, tc4 t⟫ = -(2 / 3) * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc3, tc4, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip35 (t : ℝ) : ⟪tc3 t, tc5 t⟫ = -(2 / 3) * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc3, tc5, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip36 (t : ℝ) : ⟪tc3 t, tc6 t⟫ = 2 / 3 * sin t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc3, tc6, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * sin t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip37 (t : ℝ) : ⟪tc3 t, tc7 t⟫ = 2 / 3 * cos t - 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc3, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((1) * cos t) * hr + (-1) * hh + (0 / 1) * hcs

theorem ip45 (t : ℝ) : ⟪tc4 t, tc5 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc4, tc5, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip46 (t : ℝ) : ⟪tc4 t, tc6 t⟫ = -1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc4, tc6, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * sin t*sin t + (-1) * cos t*cos t) * hr + (1) * hh + (-2 / 3) * hcs

theorem ip47 (t : ℝ) : ⟪tc4 t, tc7 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc4, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip56 (t : ℝ) : ⟪tc5 t, tc6 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc5, tc6, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs

theorem ip57 (t : ℝ) : ⟪tc5 t, tc7 t⟫ = -1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc5, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination ((-1) * sin t*sin t + (-1) * cos t*cos t) * hr + (1) * hh + (-2 / 3) * hcs

theorem ip67 (t : ℝ) : ⟪tc6 t, tc7 t⟫ = 1 / 3 := by
  have hcs := sin_sq_add_cos_sq t
  rw [ip]; simp only [tc6, tc7, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (0) * hr + (1) * hh + (0 / 1) * hcs


/-! ## 能量 -/

/-- 跨层的四种内积。 -/
def Φ (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (2 / 3 * cos t - 1 / 3) + f (-(2 / 3) * sin t - 1 / 3) + f (-(2 / 3) * cos t - 1 / 3) +
    f (2 / 3 * sin t - 1 / 3)

theorem energy_tc (f : ℝ → ℝ) (t : ℝ) :
    Energy (dot f) (twistedCube t) = 8 * f (1 / 3) + 4 * f (-1 / 3) + 4 * Φ f t := by
  simp only [Energy, dot, Finset.sum_filter, Fin.sum_univ_eight]
  simp only [Fin.isValue, Fin.reduceLT, ite_true, ite_false, add_zero, zero_add]
  rw [tw0, tw1, tw2, tw3, tw4, tw5, tw6, tw7]
  rw [ip01, ip02, ip03, ip04, ip05, ip06, ip07, ip12, ip13, ip14, ip15, ip16, ip17, ip23, ip24,
    ip25, ip26, ip27, ip34, ip35, ip36, ip37, ip45, ip46, ip47, ip56, ip57, ip67]
  simp only [Φ]
  ring

/-! ## 二阶导数 -/

theorem term_deriv {f : ℝ → ℝ} (hf1 : ∀ s, s < 1 → HasDerivAt f (deriv f s) s)
    {ψ ψ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hb : ∀ t, ψ t ≤ 1 / 3) (t : ℝ) :
    HasDerivAt (fun x => f (ψ x)) (deriv f (ψ t) * ψ' t) t :=
  (hf1 (ψ t) (by linarith [hb t])).comp t (hψ t)

theorem term_deriv2 {f : ℝ → ℝ}
    (hf2 : ∀ s, s < 1 → HasDerivAt (deriv f) (deriv (deriv f) s) s)
    {ψ ψ' : ℝ → ℝ} {ψ'' : ℝ} (hψ : HasDerivAt ψ (ψ' 0) 0) (hψ' : HasDerivAt ψ' ψ'' 0)
    (hb : ψ 0 < 1) :
    HasDerivAt (fun x => deriv f (ψ x) * ψ' x)
      (deriv (deriv f) (ψ 0) * ψ' 0 * ψ' 0 + deriv f (ψ 0) * ψ'') 0 :=
  ((hf2 (ψ 0) hb).comp 0 hψ).mul hψ'

theorem d_cos (a b t : ℝ) : HasDerivAt (fun x => a * cos x - b) (-(a * sin t)) t := by
  simpa using ((hasDerivAt_cos t).const_mul a).sub_const b
theorem d_sin (a b t : ℝ) : HasDerivAt (fun x => a * sin x - b) (a * cos t) t := by
  simpa using ((hasDerivAt_sin t).const_mul a).sub_const b
theorem d_negsin (a t : ℝ) : HasDerivAt (fun x => -(a * sin x)) (-(a * cos t)) t :=
  ((hasDerivAt_sin t).const_mul a).neg
theorem d_negcos (a t : ℝ) : HasDerivAt (fun x => -(a * cos x)) (a * sin t) t :=
  (((hasDerivAt_cos t).const_mul a).neg).congr_deriv (by ring)
theorem d_acos (a t : ℝ) : HasDerivAt (fun x => a * cos x) (-(a * sin t)) t := by
  simpa using (hasDerivAt_cos t).const_mul a
theorem d_asin (a t : ℝ) : HasDerivAt (fun x => a * sin x) (a * cos t) t := by
  simpa using (hasDerivAt_sin t).const_mul a

/-- 扭转立方体能量在零点的二阶导数。 -/
theorem deriv2_tc (f : ℝ → ℝ) (hf1 : ∀ s, s < 1 → HasDerivAt f (deriv f s) s)
    (hf2 : ∀ s, s < 1 → HasDerivAt (deriv f) (deriv (deriv f) s) s) :
    iteratedDeriv 2 (fun t => Energy (dot f) (twistedCube t)) 0 =
      4 * (-(2 / 3) * deriv f (1 / 3) + 2 / 3 * deriv f (-1) +
        8 / 9 * deriv (deriv f) (-1 / 3)) := by
  have hE : (fun t => Energy (dot f) (twistedCube t)) =
      fun t => 8 * f (1 / 3) + 4 * f (-1 / 3) + 4 * Φ f t := funext (energy_tc f)
  -- 四个跨层内积
  let ψ1 : ℝ → ℝ := fun x => 2 / 3 * cos x - 1 / 3
  let ψ2 : ℝ → ℝ := fun x => -(2 / 3) * sin x - 1 / 3
  let ψ3 : ℝ → ℝ := fun x => -(2 / 3) * cos x - 1 / 3
  let ψ4 : ℝ → ℝ := fun x => 2 / 3 * sin x - 1 / 3
  have b1 (t : ℝ) : ψ1 t ≤ 1 / 3 := by simp only [ψ1]; nlinarith [cos_le_one t]
  have b2 (t : ℝ) : ψ2 t ≤ 1 / 3 := by simp only [ψ2]; nlinarith [neg_one_le_sin t]
  have b3 (t : ℝ) : ψ3 t ≤ 1 / 3 := by simp only [ψ3]; nlinarith [neg_one_le_cos t]
  have b4 (t : ℝ) : ψ4 t ≤ 1 / 3 := by simp only [ψ4]; nlinarith [sin_le_one t]
  let p1 : ℝ → ℝ := fun x => -(2 / 3 * sin x)
  let p2 : ℝ → ℝ := fun x => -(2 / 3) * cos x
  let p3 : ℝ → ℝ := fun x => -(-(2 / 3) * sin x)
  let p4 : ℝ → ℝ := fun x => 2 / 3 * cos x
  have h1 (t : ℝ) : HasDerivAt ψ1 (p1 t) t := d_cos _ _ t
  have h2 (t : ℝ) : HasDerivAt ψ2 (p2 t) t := d_sin _ _ t
  have h3 (t : ℝ) : HasDerivAt ψ3 (p3 t) t := d_cos _ _ t
  have h4 (t : ℝ) : HasDerivAt ψ4 (p4 t) t := d_sin _ _ t
  let Φ1 : ℝ → ℝ := fun t => deriv f (ψ1 t) * p1 t + deriv f (ψ2 t) * p2 t +
    deriv f (ψ3 t) * p3 t + deriv f (ψ4 t) * p4 t
  have hΦ (t : ℝ) : HasDerivAt (Φ f) (Φ1 t) t :=
    (((term_deriv hf1 h1 b1 t).add (term_deriv hf1 h2 b2 t)).add
      (term_deriv hf1 h3 b3 t)).add (term_deriv hf1 h4 b4 t)
  have hD1 : deriv (fun t => 8 * f (1 / 3) + 4 * f (-1 / 3) + 4 * Φ f t) = fun t => 4 * Φ1 t := by
    funext t
    exact (((hΦ t).const_mul 4).const_add (8 * f (1 / 3) + 4 * f (-1 / 3))).deriv
  -- 二阶
  have q1 : HasDerivAt p1 (-(2 / 3 * cos 0)) 0 := d_negsin (2 / 3) 0
  have q2 : HasDerivAt p2 (-(-(2 / 3) * sin 0)) 0 := d_acos _ 0
  have q3 : HasDerivAt p3 (-(-(2 / 3) * cos 0)) 0 := d_negsin (-(2 / 3)) 0
  have q4 : HasDerivAt p4 (-(2 / 3 * sin 0)) 0 := d_acos _ 0
  have c1 : ψ1 0 < 1 := by linarith [b1 0]
  have c2 : ψ2 0 < 1 := by linarith [b2 0]
  have c3 : ψ3 0 < 1 := by linarith [b3 0]
  have c4 : ψ4 0 < 1 := by linarith [b4 0]
  have hΦ1 := (((term_deriv2 hf2 (h1 0) q1 c1).add (term_deriv2 hf2 (h2 0) q2 c2)).add
    (term_deriv2 hf2 (h3 0) q3 c3)).add (term_deriv2 hf2 (h4 0) q4 c4)
  have key : HasDerivAt (fun t => 4 * Φ1 t) _ 0 := hΦ1.const_mul 4
  rw [hE, iteratedDeriv_succ, iteratedDeriv_one, hD1, key.deriv]
  simp only [ψ1, ψ2, ψ3, ψ4, p1, p2, p3, p4, cos_zero, sin_zero]
  norm_num
  ring

/-- 第三部分：扭转立方体在零点处能量的二阶导数为负。 -/
theorem part_c (hM201 : M201) (hM202 : M202) (f : ℝ → ℝ) (hf : Spectrum f) :
    iteratedDeriv 2 (fun t => Energy (dot f) (twistedCube t)) 0 < 0 := by
  obtain ⟨L, hL, hs⟩ := spec_facts hM201 hM202 hf
  have hf1 (s : ℝ) (h : s < 1) : HasDerivAt f (deriv f s) s := by
    rw [(hs s h).2.2.1]; exact (hs s h).1
  have hf2 (s : ℝ) (h : s < 1) : HasDerivAt (deriv f) (deriv (deriv f) s) s := by
    rw [(hs s h).2.2.2]; exact (hs s h).2.1
  rw [deriv2_tc f hf1 hf2, (hs (1 / 3) (by norm_num)).2.2.1, (hs (-1) (by norm_num)).2.2.1,
    (hs (-1 / 3) (by norm_num)).2.2.2]
  have := midpoint_gap hL
  linarith

end Sphere.Work.M802
