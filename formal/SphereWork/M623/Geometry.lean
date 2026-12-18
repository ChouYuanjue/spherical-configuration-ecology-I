/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Geometry.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Base

/-!
# Scaled chart

The variables are a scale h, a two-dimensional displacement z and a
stable vector v. The actual chart arguments are h z and h² v.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

abbrev Chart := (ℝ × Plane) × S

def point (x : Chart) : V := pentChart (x.1.1 • x.1.2) (x.1.1^2 • (x.2 : V))

def edge (x : Chart) (i j : I) : ℝ := ⟪point x i,point x j⟫

def leading (x : Chart) := criticalMode ((2:ℝ) • x.1.2)

def velocity (x : Chart) := criticalMode x.1.2 + x.1.1 • (x.2 : V)

def correction (x : Chart) : V := fun i =>
  let b := ‖velocity x i‖^2
  (1+x.1.1^2*b)⁻¹ • ((2:ℝ) • (x.2 : V) i - (2*b) • bipyramid i -
    (x.1.1*b) • leading x i)

def first (x : Chart) (i j : I) := edgeD bipyramid (leading x) i j

def second (x : Chart) (i j : I) :=
  secondEdge bipyramid (leading x) (correction x) i j + x.1.1 *
    (crossEdge (leading x) (correction x) i j + x.1.1 * ⟪correction x i,correction x j⟫)

private theorem chart_algebra (h : ℝ) (P Z v : E) :
    let q := Z + h • v
    let b := ‖q‖^2
    (1+‖h • q‖^2)⁻¹ • ((1-‖h • q‖^2) • P + (2:ℝ) • h • q) =
      P + h • ((2:ℝ) • Z + h • ((1+h^2*b)⁻¹ •
        ((2:ℝ) • v - (2*b) • P - (h*b) • (2:ℝ) • Z))) := by
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hpos : 0 < 1 + h^2 * ‖Z+h • v‖^2 := by positivity
  apply (smul_right_injective E hpos.ne')
  dsimp only
  rw [smul_inv_smul₀ hpos.ne',smul_add (1 + _ : ℝ),smul_comm (1 + _ : ℝ) h,smul_add (1 + _ : ℝ),smul_comm (1 + _ : ℝ) h,
    smul_inv_smul₀ hpos.ne']
  module

theorem point_eq (x : Chart) :
    point x = bipyramid + secant x.1.1 (leading x) (correction x) := by
  funext i
  simp only [point,pentChart,leading,correction,velocity,secant,mode_smul,Pi.add_apply,
    Pi.smul_apply]
  rw [show x.1.1 • criticalMode x.1.2 i + x.1.1^2 • (x.2 : V) i =
    x.1.1 • (criticalMode x.1.2 i + x.1.1 • (x.2 : V) i) by
      rw [smul_add,smul_smul,sq]]
  exact chart_algebra _ _ _ _

theorem point_zero (z : Plane) (v : S) : point ((0,z),v) = bipyramid := by
  rw [point_eq]
  simp [secant]

theorem edge_zero (z : Plane) (v : S) (i j : I) :
    edge ((0,z),v) i j = ⟪bipyramid i,bipyramid j⟫ := by
  rw [edge,point_zero]

theorem edge_split (x : Chart) (i j : I) :
    edge x i j - ⟪bipyramid i,bipyramid j⟫ =
      x.1.1 * (first x i j + x.1.1 * second x i j) := by
  rw [edge,point_eq]
  exact secant_dot _ _ _ _ i j

private theorem chart_unit (P u : E) (hp : ‖P‖ = 1) (hu : ⟪P,u⟫ = 0) :
    ‖(1+‖u‖^2)⁻¹ • ((1-‖u‖^2) • P + (2:ℝ) • u)‖ = 1 := by
  have he : ‖(1-‖u‖^2) • P + (2:ℝ) • u‖^2 = (1+‖u‖^2)^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hu,
      norm_smul,norm_smul,hp,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
      sq_abs,sq_abs]
    ring
  have h : 0 < 1 + ‖u‖^2 := by positivity
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h,
    (sq_eq_sq₀ (norm_nonneg _) h.le).mp he,inv_mul_cancel₀ h.ne']

theorem point_unit (x : Chart) : UnitPoints (point x) := by
  intro i
  apply chart_unit _ _ (unit_P i)
  have hv : inStableBlock (x.2 : V) := x.2.property
  rw [inner_add_right,mode_tangent _ i,Pi.smul_apply,real_inner_smul_right,hv.1.1 i,
    mul_zero,add_zero]

theorem leading_smooth : ContDiff ℝ ∞ leading := by
  unfold leading
  exact mode_smooth.comp (by fun_prop)

theorem velocity_smooth : ContDiff ℝ ∞ velocity :=
  (mode_smooth.comp (contDiff_snd.comp contDiff_fst)).add
    ((contDiff_fst.comp contDiff_fst).smul (toV_smooth.comp contDiff_snd))

attribute [local fun_prop] ContDiff.inner ContDiffAt.inner

set_option maxHeartbeats 1000000 in
theorem correction_smooth : ContDiff ℝ ∞ correction := by
  have h₁ := toV_smooth
  have h₂ := leading_smooth
  have h₃ := velocity_smooth
  refine contDiff_pi.mpr fun i => ?_
  unfold correction
  simp only [← real_inner_self_eq_norm_sq]
  have hd : ContDiff ℝ ∞ (fun x : Chart =>
      1 + x.1.1^2 * ⟪velocity x i,velocity x i⟫) := by fun_prop
  have h₄ : ContDiff ℝ ∞ (fun x : Chart => (x.2 : V) i) :=
    contDiff_pi.mp (h₁.comp contDiff_snd) i
  have h₅ := (contDiff_pi.mp h₂) i
  have h₆ := (contDiff_pi.mp h₃) i
  have hn := h₆.inner ℝ h₆
  have hl : ContDiff ℝ ∞ (fun x : Chart => (2:ℝ) • (x.2 : V) i) :=
    (show ContDiff ℝ ∞ (fun _ : Chart => (2:ℝ)) from contDiff_const).smul h₄
  have hm : ContDiff ℝ ∞ (fun x : Chart =>
      (2*⟪velocity x i,velocity x i⟫) • bipyramid i) :=
    (contDiff_const.mul hn).smul contDiff_const
  have hr : ContDiff ℝ ∞ (fun x : Chart =>
      (x.1.1 * ⟪velocity x i,velocity x i⟫) • leading x i) :=
    ((contDiff_fst.comp contDiff_fst).mul hn).smul h₅
  exact (hd.inv (fun x => by dsimp; rw [real_inner_self_eq_norm_sq]; positivity)).smul
    ((hl.sub hm).sub hr)

theorem point_smooth : ContDiff ℝ ∞ point := by
  rw [show point = _ from funext point_eq]
  unfold secant
  have := leading_smooth
  have := correction_smooth
  fun_prop

theorem edge_smooth (i j : I) : ContDiff ℝ ∞ (fun x => edge x i j) :=
  ((contDiff_pi.mp point_smooth) i).inner ℝ ((contDiff_pi.mp point_smooth) j)

theorem first_smooth (i j : I) : ContDiff ℝ ∞ (fun x => first x i j) := by
  have := leading_smooth
  unfold first edgeD
  fun_prop

theorem second_smooth (i j : I) : ContDiff ℝ ∞ (fun x => second x i j) := by
  have := leading_smooth
  have := correction_smooth
  unfold second secondEdge crossEdge edgeD
  fun_prop

end
end Sphere.Proofs.M623
